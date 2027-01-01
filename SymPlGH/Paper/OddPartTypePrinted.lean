module

public import SymPlGH.Paper.ReductionTypePrinted
public import SymPlGH.Paper.QuadraticOddPartPrinted

/-!
# The odd part of `Ψ` has finite type (part of Theorem 11.1(b))

The odd part `𝒲_odd` of `Ψ` has the matrix `χ`, the character table of an abelian
group `Ξ` of odd order, and weights `g_{d₁} ⋯ g_{d_k}` of the form (Q). The value of
every gadget of `𝒲_odd` (with sides, plane or not, its edges joining the two
sides) is of the form (Q) as a function of the coordinates of its terminals, and
so the values of its gadgets with given sides of the terminals lie on finitely
many lines (Lemma 11.3).

* `unitPairing`: the character table as a pairing of `Ξ` with `Ξ^`.
* `oddGadget_isQuadraticMark`: the value of a gadget of the odd part, read on the
  coordinates of the terminals, is of the form (Q).
* `oddGadget_lines_finite`: at given sides of the terminals, the values lie on
  finitely many lines.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper

open PlanarCounting.Statement SymPlGH.Paper.QuadraticPhase
open scoped BigOperators Classical

section Odd

/-- The pairs of coordinates of a vertex of the odd part. -/
abbrev OddPair (G : Type) [CommGroup G] := Additive G × Additive (G →* ℂˣ)

variable {G : Type} [CommGroup G] [Fintype G] {m : ℕ} (χ : Matrix (Fin m) (Fin m) Qbar)
  (oddRows : Fin m ≃ G) (oddColumns : Fin m ≃ (G →* ℂˣ))

/-- The character table as a pairing of `Ξ` with its group of characters. -/
def unitPairing (a : Additive G) (b : Additive (G →* ℂˣ)) : ℂ := ((b.toMul) a.toMul : ℂ)

theorem isUnitBichar_unitPairing : IsUnitBichar (unitPairing (G := G)) where
  norm_one a b := by
    apply Complex.norm_eq_one_of_pow_eq_one (n := Fintype.card G)
    · show ((b.toMul a.toMul : ℂˣ) : ℂ) ^ Fintype.card G = 1
      rw [← Units.val_pow_eq_pow_val, ← map_pow, pow_card_eq_one, map_one, Units.val_one]
    · exact Fintype.card_ne_zero
  add_left a a' b := by
    show ((b.toMul (a.toMul * a'.toMul) : ℂˣ) : ℂ) = _
    rw [map_mul, Units.val_mul]; rfl
  add_right a b b' := by
    show (((b.toMul * b'.toMul) a.toMul : ℂˣ) : ℂ) = _
    rw [MonoidHom.mul_apply, Units.val_mul]; rfl

/-- The index of an odd coordinate pair on a side: the element of `Ξ` on the left,
the character on the right. -/
def oddIndex (s : Fin 2) (h : Additive G × Additive (G →* ℂˣ)) : Fin m :=
  if s = 0 then oddRows.symm h.1.toMul else oddColumns.symm h.2.toMul

variable {oddRows oddColumns}

theorem readSides_oddIndex
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    {s s' : Fin 2} (hs : s ≠ s') (h h' : Additive G × Additive (G →* ℂˣ)) :
    SymPlGH.Bridge.qbarComplexEmbedding
        (readSides χ s s' (oddIndex oddRows oddColumns s h) (oddIndex oddRows oddColumns s' h')) =
      if s = 0 then unitPairing h.1 h'.2 else unitPairing h'.1 h.2 := by
  unfold readSides oddIndex unitPairing
  rcases Fin.exists_fin_two.mp ⟨s, rfl⟩ with rfl | rfl <;>
    rcases Fin.exists_fin_two.mp ⟨s', rfl⟩ with rfl | rfl
  · exact absurd rfl hs
  · simp [read]
  · simp [read]
  · exact absurd rfl hs

/-- The coordinate pairs of `Ξ × Ξ^` read as an index and a second, unused, index. -/
def pairIndex (s : Fin 2) : Additive G × Additive (G →* ℂˣ) ≃ Fin m × Fin m where
  toFun h := (oddIndex oddRows oddColumns s h,
    if s = 0 then oddColumns.symm h.2.toMul else oddRows.symm h.1.toMul)
  invFun z := if s = 0 then (Additive.ofMul (oddRows z.1), Additive.ofMul (oddColumns z.2))
    else (Additive.ofMul (oddRows z.2), Additive.ofMul (oddColumns z.1))
  left_inv h := by
    by_cases hs : s = 0 <;> simp [oddIndex, hs]
  right_inv z := by
    by_cases hs : s = 0 <;> simp [oddIndex, hs]

/-- **The value of a gadget of the odd part is of the form (Q)** as a function of
the coordinates of the terminals: for a gadget whose edges join the two sides and
whose weights, read on `Ξ` on the left and on `Ξ^` on the right, are of the form (Q). -/
theorem oddGadget_isQuadraticMark
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    {p : ℕ} {V E : Type} [Fintype V] [Fintype E] (Gr : MultiGraph (Fin p ⊕ V) E)
    (sort : Fin p ⊕ V → Fin 2) (bip : ∀ e, sort (Gr.src e) ≠ sort (Gr.dst e))
    (w : V → Fin m → Qbar)
    (hw : ∀ v, IsQuadraticMark (fun h : OddPair G =>
      SymPlGH.Bridge.qbarComplexEmbedding (w v (oddIndex oddRows oddColumns (sort (.inr v)) h)))) :
    IsQuadraticMark (fun h : Fin p → OddPair G =>
      SymPlGH.Bridge.qbarComplexEmbedding (gadgetInstanceValue χ Gr sort w
        (fun i => oddIndex oddRows oddColumns (sort (.inl i)) (h i)))) := by
  let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
  let φ := SymPlGH.Bridge.qbarComplexEmbedding
  -- the summand on all coordinate pairs
  let pt : (Fin p → OddPair G) × (V → OddPair G) → Fin p ⊕ V → OddPair G := fun x => Sum.elim x.1 x.2
  let mk : (Fin p → OddPair G) × (V → OddPair G) → ℂ := fun x =>
    (∏ v, φ (w v (oddIndex oddRows oddColumns (sort (.inr v)) (x.2 v)))) *
      ∏ e, φ (readSides χ (sort (Gr.src e)) (sort (Gr.dst e))
        (oddIndex oddRows oddColumns (sort (Gr.src e)) (pt x (Gr.src e)))
        (oddIndex oddRows oddColumns (sort (Gr.dst e)) (pt x (Gr.dst e))))
  have hpt (u : Fin p ⊕ V) : ∃ π : (Fin p → OddPair G) × (V → OddPair G) →+ OddPair G, ∀ x, pt x u = π x := by
    rcases u with i | v
    · exact ⟨AddMonoidHom.mk' (fun x : (Fin p → OddPair G) × (V → OddPair G) => x.1 i)
        fun _ _ => rfl, fun _ => rfl⟩
    · exact ⟨AddMonoidHom.mk' (fun x : (Fin p → OddPair G) × (V → OddPair G) => x.2 v)
        fun _ _ => rfl, fun _ => rfl⟩
  have hmk : IsQuadraticMark mk := by
    refine IsQuadraticMark.mul ?_ ?_
    · refine isQuadraticMark_prod Finset.univ _ fun v _ => ?_
      exact (hw v).comp (AddMonoidHom.mk'
        (fun x : (Fin p → OddPair G) × (V → OddPair G) => x.2 v) fun _ _ => rfl)
    · refine isQuadraticMark_prod Finset.univ _ fun e _ => ?_
      obtain ⟨πs, hs⟩ := hpt (Gr.src e)
      obtain ⟨πd, hd⟩ := hpt (Gr.dst e)
      have he : (fun x : (Fin p → OddPair G) × (V → OddPair G) => φ (readSides χ (sort (Gr.src e)) (sort (Gr.dst e))
          (oddIndex oddRows oddColumns (sort (Gr.src e)) (pt x (Gr.src e)))
          (oddIndex oddRows oddColumns (sort (Gr.dst e)) (pt x (Gr.dst e))))) =
          fun x => if sort (Gr.src e) = 0 then unitPairing (πs x).1 (πd x).2
            else unitPairing (πd x).1 (πs x).2 := by
        funext x
        rw [readSides_oddIndex χ read (bip e), hs, hd]
      rw [he]
      by_cases h0 : sort (Gr.src e) = 0
      · simp only [h0, ite_true]
        exact isUnitBichar_unitPairing.isQuadraticMark.comp
          (AddMonoidHom.mk' (fun x => ((πs x).1, (πd x).2)) fun x y => by
            simp only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk])
      · simp only [h0, ite_false]
        exact isUnitBichar_unitPairing.isQuadraticMark.comp
          (AddMonoidHom.mk' (fun x => ((πd x).1, (πs x).2)) fun x y => by
            simp only [map_add, Prod.fst_add, Prod.snd_add, Prod.mk_add_mk])
  -- summing the inner coordinate pairs counts every index `m ^ |V|` times
  have hsum (h : Fin p → OddPair G) : ∑ y : V → OddPair G, mk (h, y) =
      (Fintype.card (V → Fin m) : ℂ) * φ (gadgetInstanceValue χ Gr sort w
        (fun i => oddIndex oddRows oddColumns (sort (.inl i)) (h i))) := by
    let e : (V → OddPair G) ≃ (V → Fin m) × (V → Fin m) :=
      (Equiv.piCongrRight fun v => pairIndex (oddRows := oddRows) (oddColumns := oddColumns)
        (sort (.inr v))).trans (Equiv.arrowProdEquivProdArrow _ _ _)
    rw [← e.symm.sum_comp, Fintype.sum_prod_type]
    unfold gadgetInstanceValue
    rw [map_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun α _ => ?_
    have hidx (β : V → Fin m) (v : V) :
        oddIndex oddRows oddColumns (sort (.inr v)) (e.symm (α, β) v) = α v := by
      show ((pairIndex (sort (.inr v))) ((pairIndex (sort (.inr v))).symm (α v, β v))).1 = α v
      rw [Equiv.apply_symm_apply]
    have hconst : ∀ β : V → Fin m, mk (h, e.symm (α, β)) = φ ((∏ v, w v (α v)) *
        ∏ e', readSides χ (sort (Gr.src e')) (sort (Gr.dst e'))
          (Sum.elim (fun i => oddIndex oddRows oddColumns (sort (.inl i)) (h i)) α (Gr.src e'))
          (Sum.elim (fun i => oddIndex oddRows oddColumns (sort (.inl i)) (h i)) α (Gr.dst e'))) := by
      intro β
      simp only [mk, map_mul, map_prod, hidx]
      congr 1
      refine Finset.prod_congr rfl fun e' _ => ?_
      congr 2
      · rcases Gr.src e' with i | v
        · rfl
        · exact hidx β v
      · rcases Gr.dst e' with i | v
        · rfl
        · exact hidx β v
    simp only [hconst, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
  have hcard : (Fintype.card (V → Fin m) : ℂ) ≠ 0 := by
    have : 0 < Fintype.card (V → Fin m) := by
      rw [Fintype.card_fun, Fintype.card_fin]
      exact pow_pos (Fin.pos (oddRows.symm 1)) _
    exact_mod_cast this.ne'
  have := (isQuadraticMark_const (A := Fin p → OddPair G) (inv_ne_zero hcard)).mul hmk.sum_snd
  convert this using 2 with h
  rw [hsum, inv_mul_cancel_left₀ hcard]

private theorem lines_finite_of_injective'' {K X Y : Type*} [Field K] [AddCommGroup X] [Module K X]
    [AddCommGroup Y] [Module K Y] (Φ : X →ₗ[K] Y) (hΦ : Function.Injective Φ) (Z : Set X)
    (S : Set Y) (hS : ((fun y => Submodule.span K {y}) '' S).Finite) (hZ : ∀ z ∈ Z, Φ z ∈ S) :
    ((fun z => Submodule.span K {z}) '' Z).Finite := by
  refine (hS.preimage (Submodule.map_injective_of_injective hΦ).injOn).subset ?_
  rintro _ ⟨z, hz, rfl⟩
  refine ⟨Φ z, hZ z hz, ?_⟩
  change Submodule.span K {Φ z} = Submodule.map Φ (Submodule.span K {z})
  rw [Submodule.map_span, Set.image_singleton]

/-- **The odd part has finite type** (Lemma 11.3, at given sides of the terminals):
the values of the gadgets of the odd part whose edges join the two sides, with
weights of the form (Q), lie on finitely many lines. -/
theorem oddGadget_lines_finite
    (read : ∀ i j, SymPlGH.Bridge.qbarComplexEmbedding (χ i j) = (oddColumns j (oddRows i) : ℂ))
    {p : ℕ} (word : Fin p → Fin 2) :
    ((fun F => Submodule.span ℂ {F}) ''
      {F : (Fin p → Fin m) → ℂ | ∃ (V E : Type) (_ : Fintype V) (_ : Fintype E)
        (Gr : MultiGraph (Fin p ⊕ V) E) (sort : V → Fin 2) (w : V → Fin m → Qbar),
        (∀ e, Sum.elim word sort (Gr.src e) ≠ Sum.elim word sort (Gr.dst e)) ∧
        (∀ v, IsQuadraticMark (fun h : OddPair G => SymPlGH.Bridge.qbarComplexEmbedding
          (w v (oddIndex oddRows oddColumns (sort v) h)))) ∧
        F = fun αT => SymPlGH.Bridge.qbarComplexEmbedding
          (gadgetInstanceValue χ Gr (Sum.elim word sort) w αT)}).Finite := by
  let _ : Fintype (G →* ℂˣ) := Fintype.ofEquiv _ oddColumns
  let ρ : (Fin p → OddPair G) → (Fin p → Fin m) := fun h i => oddIndex oddRows oddColumns (word i) (h i)
  have ρsurj : Function.Surjective ρ := fun α =>
    ⟨fun i => (pairIndex (oddRows := oddRows) (oddColumns := oddColumns) (word i)).symm (α i, α i),
      funext fun i => by
        show ((pairIndex (word i)) ((pairIndex (word i)).symm (α i, α i))).1 = α i
        rw [Equiv.apply_symm_apply]⟩
  let Ψ : ((Fin p → Fin m) → ℂ) →ₗ[ℂ] ((Fin p → OddPair G) → ℂ) := LinearMap.funLeft ℂ ℂ ρ
  have Ψinj : Function.Injective Ψ := LinearMap.funLeft_injective_of_surjective _ _ _ ρsurj
  let N := Fintype.card (Additive G) * Fintype.card (Additive (G →* ℂˣ))
  have hN : 0 < N := Nat.mul_pos Fintype.card_pos Fintype.card_pos
  have kill : ∀ h : Fin p → OddPair G, N • h = 0 := fun h => funext fun i => Prod.ext
    (SymPlGH.Paper.QuadraticPhase.kill_card_A (h i).1) (SymPlGH.Paper.QuadraticPhase.kill_card_B (h i).2)
  refine lines_finite_of_injective'' Ψ Ψinj _ (Ψ '' _) (finite_lines_of_marks _ ?_ N hN kill)
    (fun F hF => Set.mem_image_of_mem Ψ hF)
  rintro _ ⟨_, ⟨V, E, _, _, Gr, sort, w, bip, hw, rfl⟩, rfl⟩
  exact oddGadget_isQuadraticMark χ read Gr (Sum.elim word sort) bip w hw

end Odd

end SymPlGH.Paper
