module

public import SymPlGH.Paper.Section14StepsEntranceVertex

/-!
# A vertex on the legs of a string and its duals (Section 14.4, Lemma 14.19)

For maps `a` and `b` from a colour leg into a wire type `t` and its dual (realisable at currents `c_A`,
`c_B`), the vertex of that colour with one leg through `a`, one through `b` and `m + 1` more through `b`,
with currents of zero sum, gives the realisable vector `∑_y a(·, y) ⊗ b(·, y) ⊗ b(·, y)^{⊗ (m + 1)}` on
`𝕐 ⊗ 𝕐^∨ ⊗ 𝕐_{m+1}^∨` (`realisable_fan`): the juxtaposed maps are closed at one inner vertex
(`currentCodeMapBank_copyInputs`), and the dual of the string is the juxtaposition of the duals in the
reverse order (`realisableC_leftDuals`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.StepsEntranceBoxes

open Matrix SymPlGH.Paper.StepsWireSystem SymPlGH.Paper.StepsFiveWire SymPlGH.TwoSorted
  SymPlGH.TwoSorted.MarkedRectangularOperator
open scoped Kronecker

/-- Left-nested powers of a type: `Y`, `Y × Y`, `(Y × Y) × Y`, … -/
def LeftPowTy (Y : Type) : ℕ → Type
  | 0 => Y
  | n + 1 => LeftPowTy Y n × Y

instance instFintypeLX (Y : Type) [Fintype Y] : ∀ n, Fintype (LeftPowTy Y n)
  | 0 => inferInstanceAs (Fintype Y)
  | n + 1 => @instFintypeProd _ _ (instFintypeLX Y n) _

instance instDecEqLX (Y : Type) [DecidableEq Y] : ∀ n, DecidableEq (LeftPowTy Y n)
  | 0 => inferInstanceAs (DecidableEq Y)
  | n + 1 => @instDecidableEqProd _ _ (instDecEqLX Y n) _

/-- The diagonal `(y, …, y)`. -/
def diagLX {Y : Type} (y : Y) : ∀ n, LeftPowTy Y n
  | 0 => y
  | n + 1 => ((diagLX y n, y) : LeftPowTy Y n × Y)

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P} {D : FramedProductData P R}

/-- Left-nested powers of a charged wire. -/
def leftPow {Y : Type} [Fintype Y] [DecidableEq Y] (E : ChargedWire D Y) : ∀ n, ChargedWire D (LeftPowTy Y n)
  | 0 => E
  | n + 1 => prodC (leftPow E n) E

/-- Left-nested powers of a one-leg chart. -/
def inCh {I : Type} [Fintype I] (H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ) :
    ∀ n, Matrix (Fin (n + 1) → Fin l ⊕ Fin r) (LeftPowTy I n) ℂ
  | 0 => H
  | n + 1 => orderedProductChart (inCh H n) H

/-- Left-nested juxtapositions of one map. -/
def parT {Y I : Type} (t : Matrix Y I ℂ) : ∀ n, Matrix (LeftPowTy Y n) (LeftPowTy I n) ℂ
  | 0 => t
  | n + 1 => (parT t n ⊗ₖ t : Matrix (LeftPowTy Y n × Y) (LeftPowTy I n × I) ℂ)

theorem append_const {n m : ℕ} {V : Type} (x : V) :
    Fin.append (fun _ : Fin n => x) (fun _ : Fin m => x) = fun _ => x := by
  funext i
  refine Fin.addCases (fun j => ?_) (fun j => ?_) i
  · rw [Fin.append_left]
  · rw [Fin.append_right]

/-- **Juxtaposed legs**: the left-nested juxtaposition of a map of one leg is realisable. -/
theorem bank_parT {I Y : Type} [Fintype I] [DecidableEq I] [Fintype Y] [DecidableEq Y] {sd : Bool}
    {c : D.residuePalette.PortCurrent} {H : Matrix (Fin 1 → Fin l ⊕ Fin r) I ℂ} (E : ChargedWire D Y) {t : Matrix Y I ℂ}
    (ht : t ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) E.word (fun _ => c) E.cur H E.chart) :
    ∀ n, parT t n ∈ D.residuePalette.currentCodeMapBank (fun _ : Fin (n + 1) => sd) (leftPow E n).word (fun _ => c)
      (leftPow E n).cur (inCh H n) (leftPow E n).chart
  | 0 => ht
  | n + 1 => by
    have h := D.residuePalette.currentCodeMapBank_parallel (bank_parT E ht n) ht
    have h2 := D.residuePalette.currentCodeMapBank_recastCuts h rfl rfl (u' := fun _ : Fin (n + 2) => sd)
      (v' := (leftPow E (n + 1)).word) (p' := fun _ => c) (q' := (leftPow E (n + 1)).cur)
      (by rw [append_const]; rfl) rfl (by rw [append_const]; rfl) rfl (Equiv.refl _) (Equiv.refl _)
      (A' := inCh H (n + 1)) (B' := (leftPow E (n + 1)).chart) (by ext; rfl) (by ext; rfl)
    exact h2

theorem swapMat_eq_perm (X Y : Type) [DecidableEq X] [DecidableEq Y] :
    swapMat X Y = perm (Equiv.prodComm X Y) := by
  ext ⟨a, b⟩ ⟨c, d⟩
  simp only [swapMat, perm, Matrix.submatrix_apply, Matrix.one_apply, id, Equiv.prodComm_apply, Prod.swap,
    Prod.mk.injEq]
  split_ifs <;> simp_all

theorem pin_const {I : Type} [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (x : Fin l ⊕ Fin r) (i : I) :
    physicalPinChart (singleHostNumbering colour) (fun _ => x) i = if x = colour i then 1 else 0 := by
  simp only [physicalPinChart, Matrix.of_apply, singleHostNumbering, Function.Embedding.coeFn_mk]
  congr 1
  exact propext ⟨fun h => congrFun h 0, fun h => by rw [h]⟩

theorem inCh_colour {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (y : I) :
    ∀ (n : ℕ) (z : LeftPowTy I n),
      inCh (physicalPinChart (singleHostNumbering colour)) n (fun _ => colour y) z =
        if z = diagLX y n then 1 else 0
  | 0, z => by
    have zz : ∀ w : I, physicalPinChart (singleHostNumbering colour) (fun _ => colour y) w =
        if w = y then 1 else 0 := fun w => by
      rw [pin_const]
      by_cases h : w = y
      · simp [h]
      · simp [h, Ne.symm h]
    exact zz z
  | n + 1, z => by
    obtain ⟨zr, zi⟩ := z
    change orderedProductChart (inCh _ n) _ (fun _ => colour y) (zr, zi) = _
    rw [← append_const (n := n + 1) (m := 1), oPC_entry, inCh_colour colour y n zr, pin_const]
    change _ = if (zr, zi) = (diagLX y n, y) then (1 : ℂ) else 0
    by_cases h1 : zr = diagLX y n <;> by_cases h2 : zi = y <;>
      simp [h1, h2, Prod.ext_iff, @eq_comm _ y]

theorem inCh_out {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (x : Fin l ⊕ Fin r)
    (hx : x ∉ Set.range colour) :
    ∀ (n : ℕ) (z : LeftPowTy I n), inCh (physicalPinChart (singleHostNumbering colour)) n (fun _ => x) z = 0
  | 0, z => by
    have zz : ∀ w : I, physicalPinChart (singleHostNumbering colour) (fun _ => x) w = 0 := fun w => by
      rw [pin_const, if_neg (fun e => hx ⟨w, e.symm⟩)]
    exact zz z
  | n + 1, z => by
    obtain ⟨zr, zi⟩ := z
    change orderedProductChart (inCh _ n) _ (fun _ => x) (zr, zi) = _
    rw [← append_const (n := n + 1) (m := 1), oPC_entry, inCh_out colour x hx n zr, zero_mul]

section Fan

variable {ι : Type} [Fintype ι] [DecidableEq ι] {C : Matrix ι ι ℂ} (S : WireSystem C) (Fr : S.Framing D)
  (t : S.T × Bool)

/-- The reindexing of the dual of a string as left-nested duals. -/
def eL : ∀ m : ℕ, (S.wire (List.replicate (m + 1) t)).X ≃ LeftPowTy (S.wt t).X m
  | 0 => Equiv.refl _
  | m + 1 => (Equiv.prodComm (S.wt t).X (S.wire (List.replicate (m + 1) t)).X).trans
      (Equiv.prodCongr (eL m) (Equiv.refl _))

/-- **The dual of a string is the juxtaposition of the duals in the reverse order.** -/
theorem realisableC_leftDuals : ∀ m : ℕ,
    RealisableC (leftPow (Fr.frameOf t).dual m) (repFrame S Fr t m).dual (perm (eL S t m))
  | 0 => by
    have h := realisableC_id (Fr.frameOf t).dual
    rw [← perm_refl] at h
    exact h
  | m + 1 => by
    have h := RealisableC.comp (RealisableC.prod (realisableC_leftDuals m) (realisableC_id (Fr.frameOf t).dual))
      (realisableC_dualProd (Fr.frameOf t) (repFrame S Fr t m))
    rw [← perm_refl, perm_kron, swapMat_eq_perm, perm_mul] at h
    exact h

theorem parT_eL {I : Type} (b : Matrix (S.wt t).X I ℂ) (y : I) :
    ∀ (m : ℕ) (ν : (S.wire (List.replicate (m + 1) t)).X),
      parT b m (eL S t m ν) (diagLX y m) = powVec S t (fun x => b x y) (m + 1) ν
  | 0, ν => rfl
  | m + 1, ν => by
    change parT b m (eL S t m ν.2) (diagLX y m) * b ν.1 y = b ν.1 y * powVec S t (fun x => b x y) (m + 1) ν.2
    rw [parT_eL b y m ν.2, mul_comm]

theorem fan_value {I : Type} [Fintype I] [DecidableEq I] (a b : Matrix (S.wt t).X I ℂ) (m : ℕ)
    (ξ μ : (S.wt t).X) (ν : (S.wire (List.replicate (m + 1) t)).X) :
    ((a ⊗ₖ (b ⊗ₖ parT b m)).submatrix (Equiv.refl _) (Equiv.refl _) *
      Matrix.of fun (z : I × (I × LeftPowTy I m)) (_ : Unit) => ∑ y, if z = (y, (y, diagLX y m)) then (1 : ℂ) else 0)
        (ξ, (μ, eL S t m ν)) () = ∑ y, a ξ y * b μ y * powVec S t (fun x => b x y) (m + 1) ν := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Matrix.submatrix_apply, Equiv.refl_apply, kroneckerMap_apply]
  rw [parT_eL S t b y m ν]
  ring

theorem perm_id_id_mulVec {A B E E' : Type} [Fintype A] [DecidableEq A] [Fintype B] [DecidableEq B]
    [Fintype E'] [DecidableEq E'] (e : E ≃ E') (v : A × (B × E') → ℂ) (p : A × (B × E)) :
    (((1 : Matrix A A ℂ) ⊗ₖ ((1 : Matrix B B ℂ) ⊗ₖ perm e)) *ᵥ v) p = v (p.1, (p.2.1, e p.2.2)) := by
  rw [← perm_refl (A := A), ← perm_refl (A := B), perm_kron, perm_kron, perm_mulVec]
  rfl

/-- **The vertex on the legs of a string and its duals**: for maps `a` into the wire type `t` and `b` into
its dual from a colour leg, at currents `c_A`, `c_B` whose sum over the `m + 3` legs vanishes, the vector
`∑_y a(·, y) ⊗ b(·, y) ⊗ b(·, y)^{⊗ (m + 1)}` is realisable on `𝕐_1 𝕐_1^∨ 𝕐_{m+1}^∨`. -/
theorem realisable_fan {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (sd : Bool)
    {cA cB : D.residuePalette.PortCurrent} (a b : Matrix (S.wt t).X I ℂ)
    (ha : a ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).word (fun _ => cA)
      (Fr.frameOf t).cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).chart)
    (hb : b ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).dual.word (fun _ => cB)
      (Fr.frameOf t).dual.cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).dual.chart)
    (m : ℕ) (neutral : D.residuePalette.CurrentNeutral sd (cA + cB + (m + 1) • cB))
    (pf : List.replicate (m + 1) t ≠ []) :
    RealisableVector (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _))
      (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _)).dual (Fr.stringFrame (List.replicate (m + 1) t) pf).dual))
      (fun p => ∑ y, a p.1 y * b p.2.1 y * powVec S t (fun x => b x y) (m + 1) p.2.2) := by
  set H := physicalPinChart (singleHostNumbering colour) with hH
  set F := Fr.frameOf t with hF
  have h1 := D.residuePalette.currentCodeMapBank_parallel hb (bank_parT F.dual hb m)
  have h2 := D.residuePalette.currentCodeMapBank_parallel ha h1
  have e : m + 2 + 1 = 1 + (1 + (m + 1)) := by omega
  have h3 := D.residuePalette.currentCodeMapBank_recastCuts h2 e rfl (u' := fun _ => sd)
    (v' := (prodC F (prodC F.dual (leftPow F.dual m))).word)
    (p' := Fin.append (fun _ : Fin 1 => cA) (Fin.append (fun _ : Fin 1 => cB) (fun _ : Fin (m + 1) => cB)) ∘
      Fin.cast e)
    (q' := (prodC F (prodC F.dual (leftPow F.dual m))).cur)
    (by rw [append_const, append_const]; rfl) rfl rfl rfl (Equiv.refl _) (Equiv.refl _)
    (A' := (orderedProductChart H (orderedProductChart H (inCh H m))).submatrix
      (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _))
    (B' := (prodC F (prodC F.dual (leftPow F.dual m))).chart) rfl (by ext; rfl)
  have hn : D.residuePalette.CurrentNeutral sd
      (∑ i, (Fin.append (fun _ : Fin 1 => cA) (Fin.append (fun _ : Fin 1 => cB) (fun _ : Fin (m + 1) => cB)) ∘
        Fin.cast e) i) := by
    have s1 : (∑ i, (Fin.append (fun _ : Fin 1 => cA) (Fin.append (fun _ : Fin 1 => cB)
        (fun _ : Fin (m + 1) => cB)) ∘ Fin.cast e) i) = cA + cB + (m + 1) • cB := by
      rw [show (∑ i, (Fin.append (fun _ : Fin 1 => cA) (Fin.append (fun _ : Fin 1 => cB)
          (fun _ : Fin (m + 1) => cB)) ∘ Fin.cast e) i) =
          ∑ j, Fin.append (fun _ : Fin 1 => cA) (Fin.append (fun _ : Fin 1 => cB) (fun _ : Fin (m + 1) => cB)) j
        from Fintype.sum_equiv (finCongr e) _ _ (fun _ => rfl)]
      rw [Fin.sum_univ_add, Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        one_smul, add_assoc]
    rw [s1]
    exact neutral
  have h4 := currentCodeMapBank_copyInputs sd (fun _ => rfl) hn h3
  have v0 : RealisableVector (prodC F (prodC F.dual (leftPow F.dual m)))
      (fun o => ((a ⊗ₖ (b ⊗ₖ parT b m)).submatrix (Equiv.refl _) (Equiv.refl _) *
        Matrix.of fun z (_ : Unit) => ∑ x : Fin l ⊕ Fin r,
          star (((orderedProductChart H (orderedProductChart H (inCh H m))).submatrix
            (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _)) (fun _ => x) z)) o ()) := by
    refine ⟨1, one_ne_zero, ?_⟩
    convert h4 using 1
    ext o u
    simp
  have v1 := vec_map (RealisableC.prod (realisableC_id F)
    (RealisableC.prod (realisableC_id F.dual) (realisableC_leftDuals S Fr t m))) v0
  refine Eq.mpr (congrArg (RealisableVector (prodC F (prodC F.dual (repFrame S Fr t m).dual))) ?_) v1
  funext p
  refine Eq.trans ?_ (perm_id_id_mulVec (eL S t m) _ p).symm
  have hA : ∀ (x : Fin l ⊕ Fin r) (z : I × (I × LeftPowTy I m)),
      ((orderedProductChart H (orderedProductChart H (inCh H m))).submatrix
        (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _)) (fun _ => x) z =
      H (fun _ => x) z.1 * (H (fun _ => x) z.2.1 * inCh H m (fun _ => x) z.2.2) := by
    intro x z
    simp only [Matrix.submatrix_apply, Equiv.refl_apply]
    rw [show ((fun _ => x) ∘ Fin.cast e.symm : Fin (1 + (1 + (m + 1))) → Fin l ⊕ Fin r) = fun _ => x from rfl,
      ← append_const (n := 1) (m := 1 + (m + 1)), oPC_entry, ← append_const (n := 1) (m := m + 1), oPC_entry]
  have hW : ∀ z : I × (I × LeftPowTy I m), (∑ x : Fin l ⊕ Fin r, star (((orderedProductChart H
      (orderedProductChart H (inCh H m))).submatrix (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _))
        (fun _ => x) z)) = ∑ y, if z = (y, (y, diagLX y m)) then 1 else 0 := by
    intro z
    refine (Fintype.sum_of_injective colour colour.injective _ _ (fun x hx => ?_) (fun y => ?_)).symm
    · rw [hA, inCh_out colour x hx, mul_zero, mul_zero, star_zero]
    · rw [hA, hH, pin_const, pin_const, inCh_colour]
      obtain ⟨z1, z2, z3⟩ := z
      by_cases h1 : z1 = y <;> by_cases h2 : z2 = y <;> by_cases h3 : z3 = diagLX y m <;>
        simp [h1, h2, h3, @eq_comm _ (colour y), colour.injective.eq_iff]
  simp only [hW]
  exact (fan_value S t a b m p.1 p.2.1 p.2.2).symm

/-- **The fan as a box**: when `b(·, y) = λ_b γ_y g_{cl y}` and `a(·, y) = λ_a conj γ_y d_{cl y}` with unit
`γ_y`, `γ_y^n = 1` and fibres of `cl` of one size `T`, the vector of the fan is `λ_a λ_b^{n+1} T` times
`∑_J d_J ⊗ g_J ⊗ g_J^{⊗ n}`. -/
theorem fan_sum {I Cl : Type} [Fintype I] [Fintype Cl] (a b : Matrix (S.wt t).X I ℂ) (g d : Cl → (S.wt t).X → ℂ)
    (cl : I → Cl) (γ : I → ℂ) (la lb T : ℂ) (n : ℕ) (hb : ∀ μ y, b μ y = lb * γ y * g (cl y) μ)
    (ha : ∀ ξ y, a ξ y = la * star (γ y) * d (cl y) ξ) (unit : ∀ y, star (γ y) * γ y = 1)
    (roots : ∀ y, γ y ^ n = 1) (fib : ∀ F : Cl → ℂ, ∑ y, F (cl y) = T * ∑ J, F J)
    (ξ μ : (S.wt t).X) (ν : (S.wire (List.replicate n t)).X) :
    ∑ y, a ξ y * b μ y * powVec S t (fun x => b x y) n ν =
      (la * lb ^ (n + 1) * T) * ∑ J, d J ξ * g J μ * powVec S t (g J) n ν := by
  have e : ∀ y, (fun x => b x y) = (lb * γ y) • g (cl y) := fun y => funext fun x => by
    rw [hb, Pi.smul_apply, smul_eq_mul]
  have term : ∀ y, a ξ y * b μ y * powVec S t (fun x => b x y) n ν =
      (la * lb ^ (n + 1)) * (d (cl y) ξ * g (cl y) μ * powVec S t (g (cl y)) n ν) := fun y => by
    rw [e, powVec_smul, ha, hb, mul_pow, roots y]
    have u := unit y
    linear_combination (la * lb ^ (n + 1) * (d (cl y) ξ * g (cl y) μ * powVec S t (g (cl y)) n ν)) * u
  simp only [term]
  rw [← Finset.mul_sum, fib (fun J => d J ξ * g J μ * powVec S t (g J) n ν)]
  ring

variable {Cl : Type} [Fintype Cl] [DecidableEq Cl]

/-- **The box `s_1` is realisable**, given the legs `a`, `b` of a fan whose vector is a nonzero multiple of it. -/
theorem realisable_splitOne {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (sd : Bool)
    {cA cB : D.residuePalette.PortCurrent} (a b : Matrix (S.wt t).X I ℂ)
    (ha : a ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).word (fun _ => cA)
      (Fr.frameOf t).cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).chart)
    (hb : b ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).dual.word (fun _ => cB)
      (Fr.frameOf t).dual.cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).dual.chart)
    (h m : ℕ) (hm : h = m + 1) (neutral : D.residuePalette.CurrentNeutral sd (cA + cB + (m + 1) • cB))
    (c : ℂ) (g d : Cl → (S.wt t).X → ℂ) (κ : ℂ) (hκ : κ ≠ 0)
    (hab : ∀ ξ μ ν, ∑ y, a ξ y * b μ y * powVec S t (fun x => b x y) (prevHalf h 1) ν =
      κ * splitBox S t h c g d 1 (ξ, μ, ν))
    (pf : List.replicate (prevHalf h 1) t ≠ []) :
    RealisableVector (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _))
      (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _)).dual
        (Fr.stringFrame (List.replicate (prevHalf h 1) t) pf).dual)) (splitBox S t h c g d 1) := by
  have key : ∀ (n : ℕ) (e : n = m + 1) (pf : List.replicate n t ≠ []),
      RealisableVector (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _))
        (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _)).dual (Fr.stringFrame (List.replicate n t) pf).dual))
        (fun p => ∑ y, a p.1 y * b p.2.1 y * powVec S t (fun x => b x y) n p.2.2) := by
    intro n e pf
    subst e
    exact realisable_fan S Fr t colour sd a b ha hb m neutral pf
  have v := realisableVector_smul (key (prevHalf h 1) (by rw [prevHalf_one, hm]) pf) κ⁻¹ (inv_ne_zero hκ)
  refine Eq.mpr (congrArg (RealisableVector _) ?_) v
  funext p
  obtain ⟨ξ, μ, ν⟩ := p
  change splitBox S t h c g d 1 (ξ, μ, ν) =
    κ⁻¹ * ∑ y, a ξ y * b μ y * powVec S t (fun x => b x y) (prevHalf h 1) ν
  rw [hab ξ μ ν, ← mul_assoc, inv_mul_cancel₀ hκ, one_mul]

/-- **The box `s_1` is realisable**, from the legs `a`, `b` of a fan and the relations
`b(·, y) = λ_b γ_y g_{cl y}`, `a(·, y) = λ_a conj γ_y d_{cl y}` (unit `γ_y` with `γ_y^h = 1`, fibres of one size). -/
theorem realisable_splitOne_of {I : Type} [Fintype I] [DecidableEq I] (colour : I ↪ Fin l ⊕ Fin r) (sd : Bool)
    {cA cB : D.residuePalette.PortCurrent} (a b : Matrix (S.wt t).X I ℂ)
    (ha : a ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).word (fun _ => cA)
      (Fr.frameOf t).cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).chart)
    (hb : b ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).dual.word (fun _ => cB)
      (Fr.frameOf t).dual.cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).dual.chart)
    (h m : ℕ) (hm : h = m + 1) (neutral : D.residuePalette.CurrentNeutral sd (cA + cB + (m + 1) • cB))
    (c : ℂ) (hc : c ≠ 0) (g d : Cl → (S.wt t).X → ℂ) (cl : I → Cl) (γ : I → ℂ) (la lb T : ℂ)
    (hla : la ≠ 0) (hlb : lb ≠ 0) (hT : T ≠ 0)
    (hb' : ∀ μ y, b μ y = lb * γ y * g (cl y) μ) (ha' : ∀ ξ y, a ξ y = la * star (γ y) * d (cl y) ξ)
    (unit : ∀ y, star (γ y) * γ y = 1) (roots : ∀ y, γ y ^ h = 1)
    (fib : ∀ F : Cl → ℂ, ∑ y, F (cl y) = T * ∑ J, F J) (pf : List.replicate (prevHalf h 1) t ≠ []) :
    RealisableVector (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _))
      (prodC (Fr.stringFrame [t] (List.cons_ne_nil _ _)).dual
        (Fr.stringFrame (List.replicate (prevHalf h 1) t) pf).dual)) (splitBox S t h c g d 1) := by
  have roots' : ∀ y, γ y ^ prevHalf h 1 = 1 := fun y => by rw [prevHalf_one]; exact roots y
  refine realisable_splitOne S Fr t colour sd a b ha hb h m hm neutral c g d
    (la * lb ^ (prevHalf h 1 + 1) * T / c ^ h)
    (div_ne_zero (mul_ne_zero (mul_ne_zero hla (pow_ne_zero _ hlb)) hT) (pow_ne_zero _ hc)) (fun ξ μ ν => ?_) pf
  rw [fan_sum S t a b g d cl γ la lb T (prevHalf h 1) hb' ha' unit roots' fib ξ μ ν]
  change _ = _ * (c ^ h * ∑ I, d I ξ * g I μ * powVec S t (g I) (prevHalf h 1) ν)
  field_simp

theorem fan2_value {I IK Z : Type} [Fintype I] [DecidableEq I] [Fintype IK] [DecidableEq IK] [Fintype Z]
    (b : Matrix (S.wt t).X I ℂ) (m : ℕ) (dg : I → IK)
    (K : Matrix Z IK ℂ) (ν : (S.wire (List.replicate (m + 1) t)).X) (ζ : Z) :
    ((parT b m ⊗ₖ K).submatrix (Equiv.refl _) (Equiv.refl _) *
      Matrix.of fun (z : LeftPowTy I m × IK) (_ : Unit) =>
        ∑ y, if z = (diagLX y m, dg y) then (1 : ℂ) else 0) (eL S t m ν, ζ) () =
      ∑ y, powVec S t (fun x => b x y) (m + 1) ν * K ζ (dg y) := by
  rw [Matrix.mul_apply]
  simp only [Matrix.of_apply, Finset.mul_sum, mul_ite, mul_one, mul_zero]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun y _ => ?_
  rw [Finset.sum_ite_eq']
  simp only [Finset.mem_univ, if_true, Matrix.submatrix_apply, Equiv.refl_apply, kroneckerMap_apply]
  rw [parT_eL S t b y m ν]

/-- **A vertex on the legs of a dual string and of a second wire**: `m + 1` legs through `b` into the dual
of the string of `m + 1` copies of `t`, and `m + 1` legs into a wire `E` through a map `K` whose input chart
reads the diagonal `dg`, with currents of zero sum, give the realisable vector
`∑_y b(·, y)^{⊗ (m + 1)} ⊗ K(·, dg y)`. -/
theorem realisable_fan2 {I IK Z : Type} [Fintype I] [DecidableEq I] [Fintype IK] [DecidableEq IK] [Fintype Z]
    [DecidableEq Z] (colour : I ↪ Fin l ⊕ Fin r) (sd : Bool) {cB cC : D.residuePalette.PortCurrent}
    (b : Matrix (S.wt t).X I ℂ)
    (hb : b ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) (Fr.frameOf t).dual.word (fun _ => cB)
      (Fr.frameOf t).dual.cur (physicalPinChart (singleHostNumbering colour)) (Fr.frameOf t).dual.chart)
    (m : ℕ) (E : ChargedWire D Z) (AK : Matrix (Fin (m + 1) → Fin l ⊕ Fin r) IK ℂ) (dg : I → IK)
    (hdiag : ∀ y z, AK (fun _ => colour y) z = if z = dg y then 1 else 0)
    (hoff : ∀ x, x ∉ Set.range colour → ∀ z, AK (fun _ => x) z = 0) (K : Matrix Z IK ℂ)
    (hK : K ∈ D.residuePalette.currentCodeMapBank (fun _ => sd) E.word (fun _ => cC) E.cur AK E.chart)
    (neutral : D.residuePalette.CurrentNeutral sd ((m + 1) • cB + (m + 1) • cC))
    (pf : List.replicate (m + 1) t ≠ []) :
    RealisableVector (prodC (Fr.stringFrame (List.replicate (m + 1) t) pf).dual E)
      (fun p => ∑ y, powVec S t (fun x => b x y) (m + 1) p.1 * K p.2 (dg y)) := by
  set H := physicalPinChart (singleHostNumbering colour) with hH
  set F := Fr.frameOf t with hF
  have h1 := D.residuePalette.currentCodeMapBank_parallel (bank_parT F.dual hb m) hK
  have e : 2 * m + 1 + 1 = (m + 1) + (m + 1) := by omega
  have h3 := D.residuePalette.currentCodeMapBank_recastCuts h1 e rfl (u' := fun _ => sd)
    (v' := (prodC (leftPow F.dual m) E).word)
    (p' := Fin.append (fun _ : Fin (m + 1) => cB) (fun _ : Fin (m + 1) => cC) ∘ Fin.cast e)
    (q' := (prodC (leftPow F.dual m) E).cur)
    (by rw [append_const]; rfl) rfl rfl rfl (Equiv.refl _) (Equiv.refl _)
    (A' := (orderedProductChart (inCh H m) AK).submatrix (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _))
    (B' := (prodC (leftPow F.dual m) E).chart) rfl (by ext; rfl)
  have hn : D.residuePalette.CurrentNeutral sd
      (∑ i, (Fin.append (fun _ : Fin (m + 1) => cB) (fun _ : Fin (m + 1) => cC) ∘ Fin.cast e) i) := by
    have s1 : (∑ i, (Fin.append (fun _ : Fin (m + 1) => cB) (fun _ : Fin (m + 1) => cC) ∘ Fin.cast e) i) =
        (m + 1) • cB + (m + 1) • cC := by
      rw [show (∑ i, (Fin.append (fun _ : Fin (m + 1) => cB) (fun _ : Fin (m + 1) => cC) ∘ Fin.cast e) i) =
          ∑ j, Fin.append (fun _ : Fin (m + 1) => cB) (fun _ : Fin (m + 1) => cC) j
        from Fintype.sum_equiv (finCongr e) _ _ (fun _ => rfl)]
      rw [Fin.sum_univ_add]
      simp only [Fin.append_left, Fin.append_right, Finset.sum_const, Finset.card_univ, Fintype.card_fin]
    rw [s1]
    exact neutral
  have h4 := currentCodeMapBank_copyInputs sd (fun _ => rfl) hn h3
  have v0 : RealisableVector (prodC (leftPow F.dual m) E)
      (fun o => ((parT b m ⊗ₖ K).submatrix (Equiv.refl _) (Equiv.refl _) *
        Matrix.of fun z (_ : Unit) => ∑ x : Fin l ⊕ Fin r,
          star (((orderedProductChart (inCh H m) AK).submatrix
            (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _)) (fun _ => x) z)) o ()) := by
    refine ⟨1, one_ne_zero, ?_⟩
    convert h4 using 1
    ext o u
    simp
  have v1 := vec_map (RealisableC.prod (realisableC_leftDuals S Fr t m) (realisableC_id E)) v0
  refine Eq.mpr (congrArg (RealisableVector (prodC (repFrame S Fr t m).dual E)) ?_) v1
  funext p
  refine Eq.trans ?_ (perm_kron_mulVec (eL S t m) (1 : Matrix Z Z ℂ) _ p).symm
  have hA : ∀ (x : Fin l ⊕ Fin r) (z : LeftPowTy I m × IK),
      ((orderedProductChart (inCh H m) AK).submatrix
        (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _)) (fun _ => x) z =
      inCh H m (fun _ => x) z.1 * AK (fun _ => x) z.2 := by
    intro x z
    simp only [Matrix.submatrix_apply, Equiv.refl_apply]
    rw [show ((fun _ => x) ∘ Fin.cast e.symm : Fin ((m + 1) + (m + 1)) → Fin l ⊕ Fin r) = fun _ => x from rfl,
      ← append_const (n := m + 1) (m := m + 1), oPC_entry]
  have hW : ∀ z : LeftPowTy I m × IK, (∑ x : Fin l ⊕ Fin r, star (((orderedProductChart (inCh H m)
      AK).submatrix (fun pins => pins ∘ Fin.cast e.symm) (Equiv.refl _)) (fun _ => x) z)) =
        ∑ y, if z = (diagLX y m, dg y) then 1 else 0 := by
    intro z
    refine (Fintype.sum_of_injective colour colour.injective _ _ (fun x hx => ?_) (fun y => ?_)).symm
    · rw [hA, hoff x hx, mul_zero, star_zero]
    · rw [hA, hH, inCh_colour, hdiag]
      obtain ⟨z1, z2⟩ := z
      by_cases h1 : z1 = diagLX y m <;> by_cases h2 : z2 = dg y <;> simp [h1, h2]
  simp only [hW]
  rw [mulVec]
  simp only [dotProduct, Matrix.one_apply, ite_mul, one_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
    if_true]
  exact (fan2_value S t b m dg K p.1 p.2).symm

end Fan

end SymPlGH.Paper.StepsEntranceBoxes
