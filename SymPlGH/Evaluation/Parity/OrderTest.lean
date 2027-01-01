module

public import SymPlGH.Evaluation.Parity.ClassLoop
public import SymPlGH.Evaluation.Parity.BTwoNet

/-!
# The order test at physical FRT

See Section 16. Since `U_a = n^{-1/2} D_a^* S̄ D_a` with `D_a` the
diagonal of the row `S(a, ·)`, every `U_a` is unitarily similar to
`S̄ / √n`, and the order test is a statement on the powers of the core
`S`. The path of `k` edges with loops at its inner vertices (so that
every inner degree is the full period) is a realized two-mark class
network of value `S^k`. At physical FRT these tables lie on finitely
many rays, so `S^p` is a scalar matrix for some `p > 0`.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators Matrix

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)}

/-- `m` loops at the first mark. -/
theorem ClassNet.loops (hdiag : ∀ a, L.core a a = 1) {x y : ℕ} {rest : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (x :: rest) d g) (hy : y ∉ x :: rest)
    (hdy : d y = 0) :
    ∀ m : ℕ, ClassNet ι L (x :: rest) (fun nm => if nm = x then d x + 2 * m else d nm) g
  | 0 => h.congr_deg fun nm _ => by split_ifs with e <;> simp [e]
  | m + 1 => by
    have hyx : y ≠ x := fun e => hy (e ▸ List.mem_cons_self)
    have := (ClassNet.loops hdiag h hy hdy m).loop hdiag hy (by simp [hyx, hdy])
    refine this.congr_deg fun nm _ => ?_
    by_cases e : nm = x
    · simp [e]; ring
    · simp [e]

variable (L) in
/-- **The path of `k + 1` edges** as a realized two-mark network of
class value `S^{k+1}`, both marks of degree one. -/
theorem path_classNet (hdiag : ∀ a, L.core a a = 1) :
    ∀ k : ℕ, ∃ d : ℕ → ℕ, d 0 = 1 ∧ d (k + 1) = 1 ∧ (∀ m, k + 1 < m → d m = 0) ∧
      ClassNet ι L [0, k + 1] d (fun v => (L.core ^ (k + 1)) (v 0) (v (k + 1)))
  | 0 => by
    refine ⟨fun nm => if nm = 0 ∨ nm = 1 then 1 else 0, by simp, by simp, fun m hm => ?_, ?_⟩
    · simp only [ite_eq_right_iff]; omega
    · exact (ClassNet.base (by decide) 1 (by simp) (by simp)).congr fun v => by simp
  | k + 1 => by
    obtain ⟨d, hd0, hdk, hdm, N⟩ := path_classNet hdiag k
    have h2 : 2 ≤ L.period := L.toPeriodicLift.two_le_period
    have s1 : ClassNet ι L [k + 1, 0] d _ := N.rotate
    have s2 := s1.prepend (u := k + 2) (by simp) (hdm _ (by omega))
    have s3 := s2.edge 1
    have s4 : ClassNet ι L [k + 1, 0, k + 2] _ _ := s3.rotate
    have s5 := s4.loops hdiag (y := k + 3) (by simp) (by simp [addDeg]; exact hdm _ (by omega))
      ((L.period - 2) / 2)
    have s6 := s5.hide (by
      simp only [ite_true, addDeg]
      simp [hdk]
      have : 1 + 1 + 2 * ((L.period - 2) / 2) = L.period := by
        have he : Even L.period := L.toPeriodicLift.period_even
        obtain ⟨r, hr⟩ := he
        omega
      rw [show (2 : ℕ) + 2 * ((L.period - 2) / 2) = L.period by omega])
    refine ⟨_, ?_, ?_, fun m hm => ?_, s6.congr fun v => ?_⟩
    · simp [addDeg, hd0]
    · simp [addDeg, hdm (k + 2) (by omega)]
    · simp [addDeg]
      split_ifs <;> first | omega | exact hdm m (by omega)
    · rw [show L.core ^ (k + 1 + 1) = L.core ^ (k + 1) * L.core from pow_succ _ _, Matrix.mul_apply]
      refine Finset.sum_congr rfl fun c _ => ?_
      simp only [Function.update_apply]
      simp [lift_core_symm L c]

/-- The physical two-mark tensor of the path of `k + 1` edges, read
through the classes. -/
theorem path_tensor (hdiag : ∀ a, L.core a a = 1) (k : ℕ) :
    ∃ f ∈ ordinaryMarkedTensors M 2, ∃ κ : ℂ, κ ≠ 0 ∧ ∀ x : Fin 2 → Fin q,
      ι (f x) = κ * (L.rowPhase (x 0) * L.rowPhase (x 1)) *
        (L.core ^ (k + 1)) (L.rowClass (x 0)) (L.rowClass (x 1)) := by
  obtain ⟨d, hd0, hdk, -, N⟩ := path_classNet L hdiag k
  obtain ⟨hw, -, f, hf, κ, hκ, hval⟩ := N
  refine ⟨f, degTensors_mem_values hf, κ, hκ, fun x => ?_⟩
  rw [hval x]
  have a0 := assign_get L hw x 0
  have a1 := assign_get L hw x 1
  have p2 : ∀ F : Fin ([0, k + 1] : List ℕ).length → ℂ, ∏ i, F i = F 0 * F 1 :=
    fun F => Fin.prod_univ_two F
  rw [p2]
  simp only [List.get_eq_getElem] at a0 a1 ⊢
  simp only [Fin.val_zero, Fin.val_one, List.getElem_cons_zero, List.getElem_cons_succ] at a0 a1 ⊢
  rw [hd0, hdk, a0, a1, pow_one, pow_one]

/-- **The order test is necessary at physical FRT** (Lemma 16.5): some power
of the core is a scalar matrix. -/
theorem core_pow_scalar_of_frt (hdiag : ∀ a, L.core a a = 1) (frt : OrdinaryFRT M) :
    ∃ p, 0 < p ∧ ∃ μ : ℂ, L.core ^ p = μ • (1 : Matrix (Fin L.order) (Fin L.order) ℂ) := by
  choose f hf κ hκ hval using path_tensor (L := L) hdiag
  have hfin := (ordinaryFRT_iff_distinct M).mp frt 2
  let rays : ℕ → {r // r ∈ SymPlGH.projectiveRay K '' ordinaryMarkedTensors M 2} :=
    fun k => ⟨SymPlGH.projectiveRay K (f k), _, hf k, rfl⟩
  have : Finite {r // r ∈ SymPlGH.projectiveRay K '' ordinaryMarkedTensors M 2} :=
    hfin.to_subtype
  obtain ⟨i, j, hij, heq⟩ := Finite.exists_ne_map_eq_of_infinite rays
  wlog hlt : i < j generalizing i j
  · exact this j i (Ne.symm hij) heq.symm (lt_of_le_of_ne (not_lt.mp hlt) (Ne.symm hij))
  have hray : SymPlGH.projectiveRay K (f i) = SymPlGH.projectiveRay K (f j) :=
    congrArg Subtype.val heq
  obtain ⟨c, hc⟩ := (SymPlGH.projectiveRay_eq_iff K (f i) (f j)).mp hray
  have hsurj : Function.Surjective L.rowClass := by
    intro a
    have : 0 < Fintype.card {x // L.rowClass x = a} := L.row_card a ▸ L.rowSize_pos
    obtain ⟨⟨x, hx⟩⟩ := Fintype.card_pos_iff.mp this
    exact ⟨x, hx⟩
  set lam : ℂ := ι (c : K) * κ i / κ j
  have hentry : ∀ a b, (L.core ^ (j + 1)) a b = lam * (L.core ^ (i + 1)) a b := by
    intro a b
    let x : Fin 2 → Fin q := ![(hsurj a).choose, (hsurj b).choose]
    have hx0 : L.rowClass (x 0) = a := (hsurj a).choose_spec
    have hx1 : L.rowClass (x 1) = b := (hsurj b).choose_spec
    have e1 := hval j x
    have e2 : ι (f j x) = ι (c : K) * ι (f i x) := by
      rw [← hc]; simp [Units.smul_def]
    rw [hval i x, hx0, hx1] at e2
    rw [hx0, hx1] at e1
    have hph : L.rowPhase (x 0) * L.rowPhase (x 1) ≠ 0 :=
      mul_ne_zero (L.rowPhase_ne_zero _) (L.rowPhase_ne_zero _)
    have hk := hκ j
    have := e1.symm.trans e2
    have h3 : (κ j * (L.core ^ (j + 1)) a b - ι (c : K) * κ i * (L.core ^ (i + 1)) a b) *
        (L.rowPhase (x 0) * L.rowPhase (x 1)) = 0 := by linear_combination this
    have h4 := (mul_eq_zero.mp h3).resolve_right hph
    simp only [lam]
    field_simp
    linear_combination h4
  have hmat : L.core ^ (j + 1) = lam • L.core ^ (i + 1) := by
    ext a b; rw [hentry]; simp
  have hdet : IsUnit L.core := by
    rw [Matrix.isUnit_iff_isUnit_det]
    have h := congrArg Matrix.det L.hadamard
    rw [Matrix.det_mul, Matrix.det_smul, Matrix.det_one, mul_one] at h
    have hn : ((L.order : ℂ)) ^ Fintype.card (Fin L.order) ≠ 0 :=
      pow_ne_zero _ (by exact_mod_cast L.order_pos.ne')
    refine isUnit_iff_ne_zero.mpr fun h0 => hn ?_
    rw [← h, h0, zero_mul]
  refine ⟨j - i, by omega, lam, ?_⟩
  have hu := hdet.pow (i + 1)
  apply hu.mul_right_cancel
  rw [← pow_add, show j - i + (i + 1) = j + 1 by omega, hmat, Matrix.smul_mul, Matrix.one_mul]

end SymPlGH.Evaluation.Parity
