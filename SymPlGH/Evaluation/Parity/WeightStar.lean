module

public import SymPlGH.Evaluation.Parity.ClassNet
public import SymPlGH.Evaluation.Parity.Moments
public import SymPlGH.Evaluation.Parity.BTwoNet

/-!
# Twin paths and weight leaves of the parity calculus

See Section 17 (the parity calculus at every typed boundary): twin edges and the star, for an ordinary sheet with no
fields. Class networks (`ClassNet`) gain three operations:

* `ClassNet.rotateN`: moving the first `j` marks to the end;
* `ClassNet.hide_moment`: closing the first mark of any degree `e`; its class
  is summed with the moment `W_a(e) = ∑_{x ∈ a} β_x^e` (`liftMoment`);
* `ClassNet.attach_twin`: a twin path between the first and the last mark, an
  edge `B` to a new summed middle vertex followed by `h - 1` parallel edges,
  which multiplies the class value by `n [C(ℓ) = C(z)]` (`n` the order), the
  physical degrees growing by `1` at the last mark and `h - 1` at the first
  (`h` the period): the twin comparison `D(ℓ, z) = [C(ℓ) = C(z)] β_ℓ β̄_z`.

`ClassNet.weight_leaf`: `r ≥ 1` twin paths from a new leaf to the first mark
`z`, the leaf then closed, multiply the class value by `n^r W_{C(z)}(r)` and
raise the degree at `z` by `(h - 1) r`, the phase `β_z^{(h-1) r} = β_z^{-r}`
of the star of 3.6.
-/

@[expose] public section

set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Evaluation.Parity

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Assembly
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)}

/-- Moving the first mark to the end, as a list rotation. -/
theorem ClassNet.rotateOne {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L w d g) : ClassNet ι L (w.rotate 1) d g := by
  cases w with
  | nil => simpa using h
  | cons a l => simpa [List.rotate_cons_succ] using h.rotate

/-- **Moving the first `j` marks to the end.** -/
theorem ClassNet.rotateN {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (h : ClassNet ι L w d g) (j : ℕ) : ClassNet ι L (w.rotate j) d g := by
  induction j with
  | zero => simpa using h
  | succ j ih =>
    have := ih.rotateOne
    rwa [List.rotate_rotate] at this

/-- The sum over colours of `β^e` times a class function is the sum over
classes of the moment. -/
theorem sum_rowPhase_pow_class (e : ℕ) (G : Fin L.order → ℂ) :
    ∑ c, L.rowPhase c ^ e * G (L.rowClass c) = ∑ a, liftMoment L a e * G a := by
  unfold liftMoment
  simp only [Finset.sum_mul, ite_mul, zero_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun c _ => ?_
  rw [Finset.sum_ite_eq]
  simp

/-- **Closing the first mark of any degree**: its class is summed with the
moment of its degree. -/
theorem ClassNet.hide_moment {u n1 : ℕ} {rest : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (u :: n1 :: rest) d g) :
    ClassNet ι L (n1 :: rest) d
      (fun v => ∑ a, liftMoment L a (d u) * g (Function.update v u a)) := by
  obtain ⟨hw, hl, f, hf, κ, hκ, hval⟩ := h
  have hw1 : (n1 :: rest).Nodup := (List.nodup_cons.mp hw).2
  have hu : u ∉ n1 :: rest := (List.nodup_cons.mp hw).1
  refine ⟨hw1, fun v v' hv => Finset.sum_congr rfl fun a _ => ?_, ?_⟩
  · congr 1
    refine hl _ _ fun nm hnm => ?_
    rcases List.mem_cons.mp hnm with rfl | hnm
    · simp
    · have : nm ≠ u := fun e => hu (e ▸ hnm)
      rw [Function.update_of_ne this, Function.update_of_ne this]
      exact hv nm hnm
  have hf' := degTensors_hide (n := rest.length) hf
  refine ⟨_, hf', κ, hκ, fun p => ?_⟩
  have ps : ∀ F : Fin (u :: n1 :: rest).length → ℂ,
      ∏ i, F i = F 0 * ∏ i : Fin (n1 :: rest).length, F i.succ := fun F => Fin.prod_univ_succ F
  have key : ∀ c : Fin q, ι (f (Fin.cons c p)) =
      κ * (∏ i, L.rowPhase (p i) ^ d ((n1 :: rest).get i)) *
        (L.rowPhase c ^ d u * g (Function.update (assign L (n1 :: rest) p) u (L.rowClass c))) := by
    intro c
    rw [hval, ps]
    simp only [Fin.cons_zero, Fin.cons_succ, List.get_eq_getElem, Fin.val_zero,
      List.getElem_cons_zero, Fin.val_succ, List.getElem_cons_succ]
    have e : g (assign L (u :: n1 :: rest) (Fin.cons c p)) =
        g (Function.update (assign L (n1 :: rest) p) u (L.rowClass c)) := by
      apply hl
      intro nm hnm
      obtain ⟨i, rfl⟩ := List.get_of_mem hnm
      rw [assign_get L hw]
      refine Fin.cases ?_ (fun j => ?_) i
      · show L.rowClass c = Function.update (assign L (n1 :: rest) p) u (L.rowClass c) u
        rw [Function.update_self]
      · have hne : (n1 :: rest).get j ≠ u := fun e => hu (e ▸ List.get_mem _ j)
        have := Function.update_of_ne hne (L.rowClass c) (assign L (n1 :: rest) p)
        simp only [List.get_eq_getElem] at this hne ⊢
        rw [show (u :: n1 :: rest)[(Fin.succ j : Fin (u :: n1 :: rest).length).val] =
          (n1 :: rest)[j.val] from rfl, this, ← List.get_eq_getElem, assign_get L hw1]
        rfl
    rw [e]
    ring
  simp only [map_sum, key]
  rw [← Finset.mul_sum, sum_rowPhase_pow_class (L := L) (d u)
    (fun a => g (Function.update (assign L (n1 :: rest) p) u a))]

/-- `∑_a B(a, z)^{h-1} B(ℓ, a) = n [ℓ = z]` on the core. -/
theorem sum_core_twin (l z : Fin L.order) :
    ∑ a, L.core a z ^ (L.period - 1) * L.core l a ^ 1 =
      (L.order : ℂ) * if l = z then 1 else 0 := by
  have had := congrFun (congrFun L.hadamard l) z
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, Matrix.smul_apply, Matrix.one_apply,
    smul_eq_mul] at had
  rw [← had]
  refine Finset.sum_congr rfl fun a _ => ?_
  rw [lift_core_pow_pred, pow_one, lift_core_symm L a z]
  ring

/-- **A twin path** between the first and the last mark (3.10 at `r = 1`). -/
theorem ClassNet.attach_twin {z l m : ℕ} {R : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (z :: (R ++ [l])) d g)
    (hm : m ∉ z :: (R ++ [l])) (hdm : d m = 0) :
    ClassNet ι L (z :: (R ++ [l])) (addDeg (addDeg d m z (L.period - 1)) l m 1)
      (fun v => g v * ((L.order : ℂ) * if v l = v z then 1 else 0)) := by
  have hmz : m ≠ z := fun e => hm (by simp [e])
  have hml : m ≠ l := fun e => hm (by simp [e])
  have h1 := h.prepend hm hdm
  have h2 := h1.edge (L.period - 1)
  have h3 := h2.rotateN (R.length + 2)
  have e3 : (m :: z :: (R ++ [l])).rotate (R.length + 2) = l :: m :: z :: R := by
    rw [show m :: z :: (R ++ [l]) = (m :: z :: R) ++ [l] by simp]
    exact List.rotate_append_length_eq (m :: z :: R) [l]
  rw [e3] at h3
  have h4 := h3.edge 1
  have h5 := h4.rotateOne
  have e5 : (l :: m :: z :: R).rotate 1 = m :: z :: (R ++ [l]) := by
    simp [List.rotate_cons_succ]
  rw [e5] at h5
  have hdeg : L.period ∣ addDeg (addDeg d m z (L.period - 1)) l m 1 m := by
    have hp := L.toPeriodicLift.period_pos
    simp only [addDeg, hmz, hml, ite_true, ite_false, hdm]
    rw [show 0 + (L.period - 1) + 0 + 0 + 1 = L.period by omega]
  have h6 := h5.hide hdeg
  refine h6.congr fun v => ?_
  have loc : ∀ a, g (Function.update v m a) = g v := by
    intro a
    refine h.local' _ _ fun nm hnm => ?_
    have hne : nm ≠ m := by
      rintro rfl
      exact hm hnm
    exact Function.update_of_ne hne a v
  simp only [loc, Function.update_self, Function.update_of_ne hmz.symm,
    Function.update_of_ne hml.symm, mul_assoc]
  rw [← Finset.mul_sum, ← sum_core_twin]

/-- The degrees after twin paths through the middle names `ms` between the
marks `z` and `l`. -/
def twinDeg (L : OrdinaryLift fun x y => ι (M x y)) (d : ℕ → ℕ) (z l : ℕ) : List ℕ → ℕ → ℕ
  | [] => d
  | m :: ms => addDeg (addDeg (twinDeg L d z l ms) m z (L.period - 1)) l m 1

/-- The twin degree of a name that is neither the mark, the leaf, nor in the list is its degree `d
    nm`. -/
theorem twinDeg_other (d : ℕ → ℕ) (z l : ℕ) {nm : ℕ} :
    ∀ {ms : List ℕ}, nm ∉ ms → nm ≠ z → nm ≠ l → twinDeg L d z l ms nm = d nm
  | [], _, _, _ => rfl
  | m :: ms, h, hz, hl => by
    have hm : nm ≠ m := fun e => h (e ▸ List.mem_cons_self)
    have hms : nm ∉ ms := fun e => h (List.mem_cons_of_mem _ e)
    simp only [twinDeg, addDeg, hm, hz, hl, ite_false, add_zero]
    exact twinDeg_other d z l hms hz hl

/-- The twin degree of the leaf. -/
theorem twinDeg_leaf (d : ℕ → ℕ) {z l : ℕ} (hlz : l ≠ z) :
    ∀ {ms : List ℕ}, l ∉ ms → twinDeg L d z l ms l = d l + ms.length
  | [], _ => rfl
  | m :: ms, h => by
    have hm : l ≠ m := fun e => h (e ▸ List.mem_cons_self)
    have hms : l ∉ ms := fun e => h (List.mem_cons_of_mem _ e)
    simp only [twinDeg, addDeg, hm, hlz, ite_false, ite_true, add_zero,
      twinDeg_leaf d hlz hms, List.length_cons]
    ring

/-- The twin degree of the mark. -/
theorem twinDeg_mark (d : ℕ → ℕ) {z l : ℕ} (hlz : l ≠ z) :
    ∀ {ms : List ℕ}, z ∉ ms → twinDeg L d z l ms z = d z + (L.period - 1) * ms.length
  | [], _ => by simp [twinDeg]
  | m :: ms, h => by
    have hm : z ≠ m := fun e => h (e ▸ List.mem_cons_self)
    have hms : z ∉ ms := fun e => h (List.mem_cons_of_mem _ e)
    simp only [twinDeg, addDeg, hm, hlz.symm, ite_false, ite_true, add_zero,
      twinDeg_mark d hlz hms, List.length_cons]
    ring

/-- **Parallel twin paths** (the twin comparison): `r` paths through the middle names `ms`. -/
theorem ClassNet.attach_twins {z l : ℕ} {R : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (z :: (R ++ [l])) d g) :
    ∀ {ms : List ℕ}, (ms ++ z :: (R ++ [l])).Nodup → (∀ m ∈ ms, d m = 0) →
      ClassNet ι L (z :: (R ++ [l])) (twinDeg L d z l ms)
        (fun v => g v * ((L.order : ℂ) * if v l = v z then 1 else 0) ^ ms.length)
  | [], _, _ => h.congr fun v => by simp
  | m :: ms, hnd, hd => by
    have hnd' : (ms ++ z :: (R ++ [l])).Nodup := (List.nodup_cons.mp hnd).2
    have hmn : m ∉ ms ++ z :: (R ++ [l]) := (List.nodup_cons.mp hnd).1
    have hm : m ∉ z :: (R ++ [l]) := fun e => hmn (List.mem_append_right _ e)
    have hmms : m ∉ ms := fun e => hmn (List.mem_append_left _ e)
    have hmz : m ≠ z := fun e => hm (by simp [e])
    have hml : m ≠ l := fun e => hm (by simp [e])
    have ih := h.attach_twins hnd' fun m' hm' => hd m' (List.mem_cons_of_mem _ hm')
    have step := ih.attach_twin hm (by rw [twinDeg_other d z l hmms hmz hml]; exact hd m List.mem_cons_self)
    refine step.congr fun v => ?_
    simp only [List.length_cons, pow_succ]
    ring

/-- **A weight leaf** (the star of 3.6): `r ≥ 1` twin paths from a new leaf
`l` to the first mark `z`, the leaf closed, multiply the class value by
`n^r W_{C(z)}(r)`. -/
theorem ClassNet.weight_leaf {z l : ℕ} {R ms : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (h : ClassNet ι L (z :: R) d g) (hdl : d l = 0)
    (hnd : (ms ++ l :: z :: R).Nodup) (hdms : ∀ m ∈ ms, d m = 0) (hr : ms ≠ []) :
    ClassNet ι L (z :: R) (twinDeg L d z l ms)
      (fun v => g v * ((L.order : ℂ) ^ ms.length * liftMoment L (v z) ms.length)) := by
  have hlms : l ∉ ms ∧ (l :: z :: R).Nodup := by
    rw [List.nodup_append] at hnd
    exact ⟨fun e => hnd.2.2 l e l List.mem_cons_self rfl, hnd.2.1⟩
  have hl : l ∉ z :: R := (List.nodup_cons.mp hlms.2).1
  have hlz : l ≠ z := fun e => hl (by simp [e])
  have h1 := (h.prepend hl hdl).rotateOne
  have e1 : (l :: z :: R).rotate 1 = z :: (R ++ [l]) := by simp [List.rotate_cons_succ]
  rw [e1] at h1
  have hnd2 : (ms ++ z :: (R ++ [l])).Nodup := by
    have p : (ms ++ z :: (R ++ [l])).Perm (ms ++ l :: z :: R) := by
      refine List.Perm.append_left ms ?_
      have := (List.perm_append_singleton l (z :: R))
      simpa using this
    exact p.nodup_iff.mpr hnd
  have h2 := h1.attach_twins hnd2 hdms
  have h3 := h2.rotateN (R.length + 1)
  have e3 : (z :: (R ++ [l])).rotate (R.length + 1) = l :: z :: R := by
    rw [show z :: (R ++ [l]) = (z :: R) ++ [l] by simp]
    exact List.rotate_append_length_eq (z :: R) [l]
  rw [e3] at h3
  have h4 := h3.hide_moment
  refine h4.congr fun v => ?_
  have loc : ∀ a, g (Function.update v l a) = g v := by
    intro a
    refine h.local' _ _ fun nm hnm => ?_
    have hne : nm ≠ l := by
      rintro rfl
      exact hl hnm
    exact Function.update_of_ne hne a v
  have hpos : ms.length ≠ 0 := by simpa using hr
  rw [twinDeg_leaf d hlz hlms.1, hdl, zero_add]
  simp only [loc, Function.update_self, Function.update_of_ne hlz.symm, mul_pow, ite_pow,
    one_pow, zero_pow hpos]
  simp only [mul_ite, mul_one, mul_zero, Finset.sum_ite_eq', Finset.mem_univ, ite_true]
  ring

end SymPlGH.Evaluation.Parity
