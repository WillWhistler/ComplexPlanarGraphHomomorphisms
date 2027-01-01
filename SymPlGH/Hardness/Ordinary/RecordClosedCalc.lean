module

public import SymPlGH.Hardness.Ordinary.RecordCycle

/-!
# The calculus on outer wires with controlled factors (Section 38)

See Section 38. The calculus on
outer wires of `OCalculus` admits any nonzero factor between a tensor on outer
labels and the member of `Q` it lifts to. For the units of the closed values
the factor has to stay in a fixed multiplicative set: here the factors are
taken in a submonoid `M₀` of `ℂ` that contains the outer projection constant
and `|S|` and is closed under conjugation (`outerCalculusM`). Its members
include the outer crossing when its constant lies in `M₀`
(`crossB_memM`), and the caps of `k` blocks of nested pairs close every member
(`capsBlocks_mem`).
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Hardness.Ordinary.Residual

open SymPlGH.FiniteType SymPlGH
open scoped BigOperators ComplexConjugate Classical

variable {B S : Type} [Fintype B] [Fintype S] [DecidableEq B] [DecidableEq S]
  (Q : PlaneCalculus (B × S))

/-- **The calculus on outer wires with factors in `M₀`.** -/
def outerCalculusM (M₀ : Submonoid ℂ) (conjM : ∀ c ∈ M₀, conj c ∈ M₀)
    (hSM : (Fintype.card S : ℂ) ∈ M₀) {κP : ℂ} (hκPM : κP ∈ M₀) {proj : List (B × S) → ℂ}
    (hproj : proj ∈ Q.mem 2) (eproj : ∀ a b : B × S, proj [a, b] = κP * if a.1 = b.1 then 1 else 0) :
    PlaneCalculus B where
  mem n := {g | ∃ c ∈ M₀, (fun l => c * liftO g l) ∈ Q.mem n}
  congr := by
    rintro n f g ⟨c, hc, hf⟩ h
    exact ⟨c, hc, Q.congr hf fun l hl => by simp only [liftO]; rw [h _ (by simp [hl])]⟩
  juxt := by
    rintro m n f g ⟨c, hc, hf⟩ ⟨c', hc', hg⟩
    refine ⟨c * c', M₀.mul_mem hc hc', Q.congr (Q.juxt hf hg) fun l _ => ?_⟩
    simp only [liftO, List.map_take, List.map_drop]
    ring
  contract := by
    rintro m k f ⟨c, hc, hf⟩
    refine ⟨c * Fintype.card S, M₀.mul_mem hc hSM, Q.congr (Q.contract hf) fun l _ => ?_⟩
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
    refine ⟨conj c, conjM c hc, Q.congr (Q.mirror hf) fun l _ => ?_⟩
    simp only [liftO, List.map_reverse, map_mul]
  equality := by
    have j := Q.juxt (Q.juxt hproj Q.equality) hproj
    have c1 := Q.contract (m := 1) (k := 4) (Q.mem_cast j (by omega : 2 + 3 + 2 = 1 + 2 + 4))
    have c2 := Q.contract (m := 2) (k := 1) (Q.mem_cast c1 (by omega : 1 + 4 = 2 + 2 + 1))
    refine ⟨κP * κP, M₀.mul_mem hκPM hκPM, Q.congr c2 fun l hl => ?_⟩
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

/-- If the monoid `M₀` is closed under conjugation and contains `|S|`, `κP` and `κO`, and the
    calculus contains the projection binary `κP · [a₁ = b₁]` and the crossing quaternary `κO · [a₁
    = c₁ ∧ b₁ = d₁]`, then the crossing on outer labels belongs to the outer calculus with factors
    in `M₀`. -/
theorem crossB_memM (M₀ : Submonoid ℂ) (conjM : ∀ c ∈ M₀, conj c ∈ M₀)
    (hSM : (Fintype.card S : ℂ) ∈ M₀) {κP : ℂ} (hκPM : κP ∈ M₀) {proj : List (B × S) → ℂ}
    (hproj : proj ∈ Q.mem 2) (eproj : ∀ a b : B × S, proj [a, b] = κP * if a.1 = b.1 then 1 else 0)
    {κO : ℂ} (hκOM : κO ∈ M₀) {cross : List (B × S) → ℂ} (hcross : cross ∈ Q.mem 4)
    (ecross : ∀ a b c d : B × S, cross [a, b, c, d] = κO * if a.1 = c.1 ∧ b.1 = d.1 then 1 else 0) :
    crossB ∈ (outerCalculusM Q M₀ conjM hSM hκPM hproj eproj).mem 4 := by
  refine ⟨κO, hκOM, Q.congr hcross fun l hl => ?_⟩
  match l, hl with
  | [a, b, c, d], _ =>
    rw [ecross]
    simp [liftO, crossB]

end SymPlGH.Hardness.Ordinary.Residual

namespace SymPlGH.Hardness.Ordinary.Residual

open scoped BigOperators

variable {A : Type} [Fintype A] (P : PlaneCalculus A)

/-- The word of `k` blocks, each a word followed by its reverse. -/
def palBlocks {k n : ℕ} (β : Fin k → Fin n → A) : List A :=
  (List.ofFn fun j => List.ofFn (β j) ++ (List.ofFn (β j)).reverse).flatten

/-- **The caps of `k` blocks of nested pairs close a member.** -/
theorem capsBlocks_mem {n : ℕ} : ∀ (k : ℕ) {f : List A → ℂ}, f ∈ P.mem (k * (2 * n)) →
    (fun _ => ∑ β : Fin k → Fin n → A, f (palBlocks β)) ∈ P.mem 0
  | 0, f, hf => P.congr (P.mem_cast hf (by ring)) fun l hl => by
      rw [List.length_eq_zero_iff.mp hl]
      simp [palBlocks]
  | k + 1, f, hf => by
    have g := P.capsMiddle (p := 0) (k := k * (2 * n)) n
      (P.mem_cast hf (by ring : (k + 1) * (2 * n) = 0 + n + n + k * (2 * n)))
    have ih := capsBlocks_mem (n := n) k (P.mem_cast g (by ring))
    refine P.congr ih fun l _ => ?_
    simp only [List.take_zero, List.drop_zero, List.nil_append]
    rw [← (Fin.consEquiv fun _ : Fin (k + 1) => Fin n → A).sum_comp, Fintype.sum_prod_type, Finset.sum_comm]
    simp only [Fin.consEquiv_apply, palBlocks, List.ofFn_succ, Fin.cons_zero, Fin.cons_succ,
      List.flatten_cons, List.append_assoc]

end SymPlGH.Hardness.Ordinary.Residual
