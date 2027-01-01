module

public import SymPlGH.Hardness.Sorted.CyclesNet
public import SymPlGH.Hardness.Sorted.CyclesTwoLeg

/-!
# Section 27 and Lemma 27.7: a normalized member gives a normalized constraint

See Section 27. The Walsh transform `α ↦ walshL (ofFn α) Q`
of a normalized member `Q` of the class (diagonal nonzero exactly on the
even tuples, one at the zero tuple) satisfies `NormalFn`, the hypothesis
of the network side of Lemma 27.9 (`PlaneClass.normalFn`): its two-leg
slices at any two legs `p ≠ q` are those of `PlaneClass.twoLeg`.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open SymPlGH.IsingProbes
open scoped Classical

variable {e : ℕ} {G : Type}

/-- The list of a doubly updated tuple splices the two values into the list. -/
theorem ofFn_update_update {n : ℕ} (α : Fin n → Cube e) {p q : Fin n} (hpq : p < q)
    (a b : Cube e) :
    List.ofFn (Function.update (Function.update α p a) q b) =
      (List.ofFn α).take p ++ a ::
        ((List.ofFn α).drop (p + 1)).take (q - p - 1) ++ b :: (List.ofFn α).drop (q + 1) := by
  have hp := p.2
  have hq := q.2
  have hpq' : p.val < q.val := hpq
  apply List.ext_getElem
  · simp; omega
  · intro k h1 h2
    simp only [List.getElem_ofFn, List.getElem_append, List.getElem_cons, List.getElem_take,
      List.getElem_drop, List.length_take, List.length_drop, List.length_ofFn,
      List.length_append, List.length_cons, Function.update_apply, Fin.ext_iff]
    split_ifs <;> first | rfl | omega | (congr 1; ext; simp; omega)

variable {group : Fin e → G}

/-- The sum of constant labels is constant. -/
theorem isConst_fsum {n : ℕ} {α : Fin n → Cube e} (hα : ∀ k, IsConst group (α k)) :
    IsConst group (fsum α) :=
  isConst_listSum fun x hx => by
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
    exact hα k

/-- For a normalized member and two legs `p < q`, every two-leg slice at constant labels is a
    nonzero multiple of a product of group weights on the diagonal of the parity and zero off it. -/
theorem PlaneClass.two_lt (C : PlaneClass group) {n : ℕ} {Q : Tensor e} (hQ : Q ∈ C.mem n)
    (hev : ∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0))
    {p q : Fin n} (hpq : p < q) (α : Fin n → Cube e) (hα : ∀ k, IsConst group (α k)) :
    ∃ (κ : ℂ) (w : G → Bool → ℂ), κ ≠ 0 ∧ (∀ i β, w (group i) β ≠ 0) ∧
      ∀ a b : Cube e, walshL (List.ofFn (Function.update (Function.update α p a) q b)) Q =
        if b = cadd a (cadd (fsum α) (cadd (α p) (α q))) then κ * ∏ i, w (group i) (a i)
        else 0 := by
  have hpq' : p.val < q.val := hpq
  have hqn := q.2
  set pre := (List.ofFn α).take p
  set mid := ((List.ofFn α).drop (p + 1)).take (q - p - 1)
  set post := (List.ofFn α).drop (q + 1)
  have hmem : ∀ x ∈ pre ++ mid ++ post, IsConst group x := by
    intro x hx
    have : x ∈ List.ofFn α := by
      simp only [List.mem_append, pre, mid, post] at hx
      rcases hx with (hx | hx) | hx
      · exact List.mem_of_mem_take hx
      · exact List.mem_of_mem_drop (List.mem_of_mem_take hx)
      · exact List.mem_of_mem_drop hx
    obtain ⟨k, rfl⟩ := List.mem_ofFn.mp this
    exact hα k
  obtain ⟨κ, w, hκ, hw, hval⟩ := C.twoLeg_core hQ hev pre mid post
    (by simp [pre, mid, post]; omega) hmem
  have hd : listSum (pre ++ mid ++ post) = cadd (fsum α) (cadd (α p) (α q)) := by
    have hsplit := ofFn_update_update α hpq (α p) (α q)
    rw [Function.update_eq_self, Function.update_eq_self] at hsplit
    have hf : fsum α = listSum (List.ofFn α) := rfl
    rw [hf, hsplit]
    simp only [listSum_append, listSum_cons]
    funext i
    simp only [cadd_apply]
    cases (listSum pre) i <;> cases (listSum mid) i <;> cases (listSum post) i <;>
      cases α p i <;> cases α q i <;> rfl
  refine ⟨κ, w, hκ, hw, fun a b => ?_⟩
  rw [ofFn_update_update α hpq a b, hval a b, hd]

/-- **A normalized member gives a normalized constraint** (for Lemma 27.12). -/
theorem PlaneClass.normalFn (C : PlaneClass group) {n : ℕ} {Q : Tensor e}
    (hQ : Q ∈ C.mem n)
    (hev : ∀ as : List (Cube e), as.length = n → (∀ x ∈ as, IsConst group x) →
      (walshL as Q ≠ 0 ↔ listSum as = cube0))
    (hone : walshL (List.replicate n cube0) Q = 1) :
    NormalFn group n fun α => walshL (List.ofFn α) Q := by
  refine ⟨fun α hα => ?_, ?_, fun p q hpq α hα => ?_⟩
  · exact hev _ (by simp) fun x hx => by
      obtain ⟨k, rfl⟩ := List.mem_ofFn.mp hx
      exact hα k
  · simpa [List.ofFn_const] using hone
  · rcases lt_or_gt_of_ne hpq with h | h
    · exact C.two_lt hQ hev h α hα
    · obtain ⟨κ, w, hκ, hw, hval⟩ := C.two_lt hQ hev h α hα
      set D := cadd (fsum α) (cadd (α q) (α p))
      have hD : IsConst group D :=
        isConst_cadd (isConst_fsum hα) (isConst_cadd (hα q) (hα p))
      obtain ⟨dbits, hdb⟩ := exists_constLabel_of_isConst hD
      refine ⟨κ, fun h β => w h (xor β (dbits h)), hκ, fun i β => hw i _, fun a b => ?_⟩
      rw [Function.update_comm hpq, hval b a]
      have hDsym : cadd (fsum α) (cadd (α p) (α q)) = D := by
        simp only [D, cadd_comm (α p) (α q)]
      rw [hDsym]
      by_cases hab : b = cadd a D
      · have hba : a = cadd b D := by rw [hab, cadd_assoc, cadd_self, cadd_cube0]
        rw [ite_eq_left_of_eq_true _ _ (eq_true hba), ite_eq_left_of_eq_true _ _ (eq_true hab)]
        first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
        refine Finset.prod_congr rfl fun i _ => ?_
        rw [hab, hdb]
        simp [constLabel]
      · have hba : ¬ a = cadd b D := fun h => hab (by rw [h, cadd_assoc, cadd_self, cadd_cube0])
        rw [ite_eq_right_of_eq_false _ _ (eq_false hba), ite_eq_right_of_eq_false _ _ (eq_false hab)]

end SymPlGH.Hardness.Sorted.Cycles
