module

public import SymPlGH.Hardness.Ordinary.ResidualSums

/-!
# The calculus on outer wires Section 36 and Lemmas 37.1 and 38.2

Section 36 (the injection `L := J_F^* J_O` of an `O`-port into the
`F`-word: on a mixed word `L` is applied at every `O`-port, an injection into the `F`-word with inverse `L^*` on
each such leg) and Section 34 (the literal crossing of `O`-wires).

For a plane calculus `Q` on labels `B × S` (outer label and residual label)
containing the outer projection `κ_P [a.1 = b.1]` and the outer crossing
`κ_O [a.1 = c.1] [b.1 = d.1]`, the tensors on outer labels whose lift
`l ↦ g (l.map Prod.fst)` is, up to a nonzero factor, a member of `Q` form a
plane calculus `outerCalculus` on `B` (`F`-caps of lifts are `|S|` times the
outer caps; the outer equality is the `F`-equality between two outer
projections) with a literal crossing (`outerCalculus_isCrossing`), so the
permutation, product and power closures apply to it. Its members have
finitely many rays at a word whenever the members of `Q` do
(`outerCalculus_rays`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open SymPlGH.FiniteType SymPlGH
open scoped BigOperators ComplexConjugate Classical

variable {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S] [Nonempty S]
  (Q : PlaneCalculus (B × S))

/-- The lift of a tensor on outer labels. -/
def liftO (g : List B → ℂ) : List (B × S) → ℂ := fun l => g (l.map Prod.fst)

/-- **The calculus on outer wires.** -/
def outerCalculus {κP : ℂ} (hκP : κP ≠ 0) {proj : List (B × S) → ℂ} (hproj : proj ∈ Q.mem 2)
    (eproj : ∀ a b : B × S, proj [a, b] = κP * if a.1 = b.1 then 1 else 0) : PlaneCalculus B where
  mem n := {g | ∃ c : ℂ, c ≠ 0 ∧ (fun l => c * liftO g l) ∈ Q.mem n}
  congr := by
    rintro n f g ⟨c, hc, hf⟩ h
    exact ⟨c, hc, Q.congr hf fun l hl => by simp only [liftO]; rw [h _ (by simp [hl])]⟩
  juxt := by
    rintro m n f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', mul_ne_zero hc hc', Q.congr (Q.juxt hf hg) fun l _ => ?_⟩
    simp only [liftO, List.map_take, List.map_drop]
    ring
  contract := by
    rintro m k f ⟨c, hc, hf⟩
    have hs : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    refine ⟨c * Fintype.card S, mul_ne_zero hc hs, Q.congr (Q.contract hf) fun l _ => ?_⟩
    simp only [liftO, List.map_append, List.map_take, List.map_drop, List.map_cons]
    rw [← Finset.mul_sum, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    simp [Finset.sum_const, Finset.card_univ]
    ring
  rotate := by
    rintro n f ⟨c, hc, hf⟩
    exact ⟨c, hc, Q.congr (Q.rotate hf) fun l _ => by simp only [liftO, List.map_rotate]⟩
  mirror := by
    rintro n f ⟨c, hc, hf⟩
    refine ⟨conj c, (map_ne_zero _).mpr hc, Q.congr (Q.mirror hf) fun l _ => ?_⟩
    simp only [liftO, List.map_reverse, map_mul]
  equality := by
    have j := Q.juxt (Q.juxt hproj Q.equality) hproj
    have c1 := Q.contract (m := 1) (k := 4) (Q.mem_cast j (by omega : 2 + 3 + 2 = 1 + 2 + 4))
    have c2 := Q.contract (m := 2) (k := 1) (Q.mem_cast c1 (by omega : 1 + 4 = 2 + 2 + 1))
    refine ⟨κP * κP, mul_ne_zero hκP hκP, Q.congr c2 fun l hl => ?_⟩
    match l, hl with
    | [a, e, c], _ =>
      simp only [List.take, List.drop, List.cons_append, List.nil_append, List.take_succ_cons,
        List.drop_succ_cons]
      have hq : ∀ z y : B × S, (eqThree [z, e, y] : ℂ) = if z = e ∧ e = y then 1 else 0 := fun z y => by
        simp only [eqThree]; by_cases h : z = e ∧ e = y <;> simp only [h, ↓reduceIte]
      simp only [hq, mul_ite, ite_mul, mul_one, mul_zero, zero_mul]
      rw [Finset.sum_eq_single e (fun y _ hy => Finset.sum_eq_zero fun z _ => by
          by_cases hz : z = e <;> simp [hz, Ne.symm hy])
        (fun h => absurd (Finset.mem_univ e) h)]
      rw [Finset.sum_eq_single e (fun z _ hz => by simp [hz]) (fun h => absurd (Finset.mem_univ e) h)]
      simp only [and_self, ↓reduceIte, eproj, liftO, List.map_cons, List.map_nil]
      show _ = κP * κP * (eqThree [a.1, e.1, c.1] : ℂ)
      simp only [eqThree]
      by_cases h1 : a.1 = e.1 <;> by_cases h2 : e.1 = c.1 <;> simp [h1, h2]

/-- The literal crossing on outer labels. -/
def crossB : List B → ℂ
  | [a, b, c, d] => if a = c ∧ b = d then 1 else 0
  | _ => 0

omit [Fintype B] in
/-- The crossing on outer labels is a crossing. -/
theorem crossB_isCrossing : IsCrossing (crossB : List B → ℂ) := fun a b c d => by
  simp only [crossB]
  by_cases h : a = c ∧ b = d <;> simp only [h, ↓reduceIte]

/-- **The outer crossing is a member of the calculus on outer wires.** -/
theorem crossB_mem {κP : ℂ} (hκP : κP ≠ 0) {proj : List (B × S) → ℂ} (hproj : proj ∈ Q.mem 2)
    (eproj : ∀ a b : B × S, proj [a, b] = κP * if a.1 = b.1 then 1 else 0)
    {κO : ℂ} (hκO : κO ≠ 0) {cross : List (B × S) → ℂ} (hcross : cross ∈ Q.mem 4)
    (ecross : ∀ a b c d : B × S, cross [a, b, c, d] = κO * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0) :
    crossB ∈ (outerCalculus Q hκP hproj eproj).mem 4 := by
  refine ⟨κO, hκO, Q.congr hcross fun l hl => ?_⟩
  match l, hl with
  | [a, b, c, d], _ =>
    rw [ecross]
    simp only [liftO, List.map_cons, List.map_nil, crossB]

/-- **Finitely many rays** pass from `Q` to the calculus on outer wires. -/
theorem outerCalculus_rays {κP : ℂ} (hκP : κP ≠ 0) {proj : List (B × S) → ℂ} (hproj : proj ∈ Q.mem 2)
    (eproj : ∀ a b : B × S, proj [a, b] = κP * if a.1 = b.1 then 1 else 0) (w : ℕ)
    (fin : (projectiveRay ℂ '' {F : (Fin w → B × S) → ℂ | ∃ f ∈ Q.mem w, ∀ a, F a = f (List.ofFn a)}).Finite) :
    (projectiveRay ℂ '' {G : (Fin w → B) → ℂ |
      ∃ g ∈ (outerCalculus Q hκP hproj eproj).mem w, ∀ b, G b = g (List.ofFn b)}).Finite := by
  let T : Set ((Fin w → B × S) → ℂ) :=
    {G | ∃ F, (∃ f ∈ Q.mem w, ∀ a, F a = f (List.ofFn a)) ∧ ∃ c : ℂ, c ≠ 0 ∧ G = c • F}
  have finT : (projectiveRay ℂ '' T).Finite := by
    refine fin.subset ?_
    rintro _ ⟨_, ⟨F, hF, c, hc, rfl⟩, rfl⟩
    exact ⟨F, hF, (Submodule.span_singleton_smul_eq (IsUnit.mk0 c hc) F).symm⟩
  obtain ⟨s0⟩ := (inferInstance : Nonempty S)
  let Φ : ((Fin w → B) → ℂ) →ₗ[ℂ] ((Fin w → B × S) → ℂ) :=
    { toFun := fun G a => G (fun i => (a i).1)
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }
  have inj : Function.Injective Φ := by
    intro G G' h
    funext b
    exact congrFun h (fun i => (b i, s0))
  refine finite_rays_of_injective Φ inj _ T ?_ finT
  rintro _ ⟨g, ⟨c, hc, hg⟩, hG⟩
  refine ⟨fun a => c * liftO g (List.ofFn a), ⟨_, hg, fun _ => rfl⟩, c⁻¹, inv_ne_zero hc, ?_⟩
  funext a
  simp only [Φ, LinearMap.coe_mk, AddHom.coe_mk, Pi.smul_apply, smul_eq_mul, liftO, List.map_ofFn, hG]
  rw [← mul_assoc, inv_mul_cancel₀ hc, one_mul]
  rfl

/-! ### The mixed crossing of an `F`-wire with an `O`-wire -/

/-- The word with its last two entries exchanged, the residual label of the
entry moved to the end replaced by `s`. -/
def swapOList (s : S) (m : ℕ) (l : List (B × S)) : List (B × S) :=
  l.take m ++ ((l.drop m).reverse.modifyHead fun a => (a.1, s))

omit [Nonempty S] in
/-- **Exchanging an `O`-slot with the last slot** through the mixed crossing
`κ [a = c] [b.1 = d.1]`: the second-to-last slot moves to the end, read
through its outer label. -/
theorem swapEndO_mem {κ : ℂ} {χ : List (B × S) → ℂ} (hχ : χ ∈ Q.mem 4)
    (cross : ∀ a b c d : B × S, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0) {m : ℕ}
    {f : List (B × S) → ℂ} (hf : f ∈ Q.mem (m + 2)) :
    (fun l => κ * ∑ s : S, f (swapOList s m l)) ∈ Q.mem (m + 2) := by
  have j := Q.juxt hf hχ
  have c1 := Q.contract (m := m + 1) (k := 3) (Q.mem_cast j (by omega : m + 2 + 4 = m + 1 + 2 + 3))
  have c2 := Q.contract (m := m) (k := 2) (Q.mem_cast c1 (by omega : m + 1 + 3 = m + 2 + 2))
  refine Q.congr c2 fun l hl => ?_
  obtain ⟨r, c, d, rfl, hr⟩ := exists_split_two hl
  simp only [List.take_left' hr, List.drop_left' hr]
  have e : ∀ z z1 : B × S,
      (r ++ z :: z :: [c, d]).take (m + 1) ++ z1 :: z1 :: (r ++ z :: z :: [c, d]).drop (m + 1) =
        (r ++ [z]) ++ z1 :: (z1 :: z :: [c, d]) := fun z z1 => by
    rw [(take_drop_split r z (z :: [c, d]) hr).1, (take_drop_split r z (z :: [c, d]) hr).2]
  simp only [e]
  have e2 : ∀ z z1 : B × S, ((r ++ [z]) ++ z1 :: (z1 :: z :: [c, d])).take (m + 2) = (r ++ [z]) ++ [z1] ∧
      ((r ++ [z]) ++ z1 :: (z1 :: z :: [c, d])).drop (m + 2) = z1 :: z :: [c, d] := fun z z1 =>
    take_drop_split (r ++ [z]) z1 _ (by simp [hr])
  simp only [fun z z1 => (e2 z z1).1, fun z z1 => (e2 z z1).2, cross, swapOList, List.take_left' hr,
    List.drop_left' hr]
  simp only [List.reverse_cons, List.reverse_nil, List.nil_append, List.singleton_append,
    List.modifyHead_cons]
  have inner : ∀ x : B × S, ∑ x_1 : B × S, f (r ++ [x] ++ [x_1]) * (κ * if x_1 = c ∧ x.1 = d.1 then 1 else 0) =
      if x.1 = d.1 then κ * f (r ++ [x, c]) else 0 := by
    intro x
    rw [Finset.sum_eq_single c (fun z1 _ h => by simp [h]) (fun h => absurd (Finset.mem_univ _) h)]
    by_cases hx : x.1 = d.1 <;> simp [hx, mul_comm]
  simp only [inner]
  rw [Fintype.sum_prod_type, Finset.sum_eq_single d.1 (fun b _ hb => Finset.sum_eq_zero fun s _ => by
      simp [hb]) (fun h => absurd (Finset.mem_univ _) h)]
  simp [Finset.mul_sum]

omit [Nonempty S] in
/-- **Pointwise products on cables** (Lemma 37.4: parallel products of
this binary on `F × O` use the two equality trees at each end with the `F/O` crossing): members at
four slots ordered `F, O, F, O`, depending only on the outer labels at the `O`-slots, have their
pointwise product, up to the factor `(κ |S|)²`, as a member. The construction crosses only an
`O`-slot with an `F`-slot. -/
theorem cableHadamard_mem {κ : ℂ} {χ : List (B × S) → ℂ} (hχ : χ ∈ Q.mem 4)
    (cross : ∀ a b c d : B × S, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
    {f g : List (B × S) → ℂ} (hf : f ∈ Q.mem 4) (hg : g ∈ Q.mem 4)
    (fO : ∀ x0 y0 x1 y1 (s : S), f [x0, y0, x1, (y1.1, s)] = f [x0, y0, x1, y1])
    (gO : ∀ x0 y0 x1 y1 (s : S), g [x0, (y0.1, s), x1, y1] = g [x0, y0, x1, y1]) :
    (fun l => (κ * Fintype.card S) ^ 2 * (f l * g l)) ∈ Q.mem 4 := by
  have A1 := Q.rotateN hg 2
  have A2 := Q.juxt hf A1
  have A3 := Q.rotateN A2 3
  have A4 := swapEndO_mem Q hχ cross (m := 6) (Q.mem_cast A3 (by omega))
  have A5 := Q.rotateN A4 1
  have A6 := mergeEnd_mem Q (m := 6) A5
  have A7 := Q.rotateN A6 5
  have A8 := mergeEnd_mem Q (m := 5) (Q.mem_cast A7 (by omega))
  have A9 := Q.rotateN A8 3
  have A10 := swapEndO_mem Q hχ cross (m := 4) (Q.mem_cast A9 (by omega))
  have A11 := Q.rotateN A10 1
  have A12 := mergeEnd_mem Q (m := 4) A11
  have A13 := Q.rotateN A12 3
  have A14 := mergeEnd_mem Q (m := 3) (Q.mem_cast A13 (by omega))
  have A15 := Q.rotateN A14 2
  refine Q.congr A15 fun l hl => ?_
  match l, hl with
  | [X0, Y0, X1, Y1], _ =>
    simp [List.rotate, swapOList]
    simp only [fO, gO, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    ring

/-- **Pointwise powers on cables**, up to a nonzero factor. -/
theorem cablePow_mem {κ : ℂ} (hκ : κ ≠ 0) {χ : List (B × S) → ℂ} (hχ : χ ∈ Q.mem 4)
    (cross : ∀ a b c d : B × S, χ [a, b, c, d] = κ * if a = c ∧ b.1 = d.1 then 1 else 0)
    {f : List (B × S) → ℂ} (hf : f ∈ Q.mem 4)
    (f1 : ∀ x0 y0 x1 y1 (s : S), f [x0, (y0.1, s), x1, y1] = f [x0, y0, x1, y1])
    (f3 : ∀ x0 y0 x1 y1 (s : S), f [x0, y0, x1, (y1.1, s)] = f [x0, y0, x1, y1]) :
    ∀ N : ℕ, ∃ c : ℂ, c ≠ 0 ∧ (fun l => c * f l ^ (N + 1)) ∈ Q.mem 4
  | 0 => ⟨1, one_ne_zero, Q.congr hf fun l _ => by simp⟩
  | N + 1 => by
    obtain ⟨c, hc, hg⟩ := cablePow_mem hκ hχ cross hf f1 f3 N
    have hS : (Fintype.card S : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr Fintype.card_ne_zero
    have h := cableHadamard_mem Q hχ cross hf hg f3 (fun x0 y0 x1 y1 s => by rw [f1])
    refine ⟨(κ * Fintype.card S) ^ 2 * c, mul_ne_zero (pow_ne_zero _ (mul_ne_zero hκ hS)) hc,
      Q.congr h fun l _ => by ring⟩

end SymPlGH.Hardness.Ordinary.Residual

namespace SymPlGH.Hardness.Ordinary

open SymPlGH.Assembly PlanarCounting.Statement SymPlGH.GHStatement SymPlGH Residual

variable {q : ℕ} {P : Presentation q} {L : OrdLift P} {X : Matrix (Fin L.order) (Fin L.order) ℝ}

end SymPlGH.Hardness.Ordinary
