module

public import SymPlGH.Evaluation.Ordinary.ClassFieldState
public import SymPlGH.Evaluation.Ordinary.ClassPlacement
public import SymPlGH.Evaluation.Parity.WeightStar
public import SymPlGH.Evaluation.Parity.BTwoNet

/-!
# Typed tensors read through the odd wire (Lemma 17.7)

A *typed tensor* is the value on twin classes of a plane gadget each of whose terminals is of degree
class `0`, `1` or `-1` modulo the period: a realized class network (`ClassNet`) whose marks have degrees
congruent to `0`, `1` or `h - 1`. Reading a leg of class `1` through the odd wire multiplies the class
value by `S̄(a, a') Σ_x S(a', x) conj W_x(r₀)` at a new leg `a'` (`oddFactor`, a multiple of the entry of
`ι(e_a) = e_a ⊗ ψ_a`), and a reversed leg by its conjugate (`revFactor`). As in the printed proof, the
leg `u` is joined by a conjugate edge to a new terminal `u'`, and `u'` by an edge to a new inner vertex
with as many loops as bring its degree to `-r₀`: both terminals become neutral (`ClassNet.odd_leg`,
`ClassNet.rev_leg`). Doing this at every leg gives a network all of whose marks are neutral, so a class
tensor (`ClassNet.typed_reading`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.PrintedFirstB2

open PlanarHom SymPlGH SymPlGH.FiniteType SymPlGH.Evaluation.Parity SymPlGH.Assembly
open SymPlGH.Evaluation.Ordinary
open scoped BigOperators

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}
  {L : OrdinaryLift fun x y => ι (M x y)}

variable (L) in
/-- The factor of a leg of class `1` read through the odd wire at the new leg `a'`:
`S̄(a, a') Σ_x S(a', x) conj W_x(r₀)`. -/
def oddFactor (r₀ : ℕ) (a a' : Fin L.order) : ℂ :=
  star (L.core a a') * ∑ x, L.core a' x * star (liftMoment L x r₀)

variable (L) in
/-- The factor of a reversed leg read through the conjugate of the odd wire: the conjugate of
`oddFactor`. -/
def revFactor (r₀ : ℕ) (a a' : Fin L.order) : ℂ := star (oddFactor L r₀ a a')

/-- **A leg of class `1` read through the odd wire.** For a network with first mark `n₀`, new names
`u` (the new leg), `z` (the inner vertex) and `y` (for its loops), the network with the new first mark
`u`, a conjugate edge between `u` and `n₀`, and the inner vertex joined to `u` and closed at degree
`h - r₀`, has the class value multiplied by `oddFactor`. -/
theorem ClassNet.odd_leg (hdiag : ∀ a, L.core a a = 1) {n0 : ℕ} {rest : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (H : ClassNet ι L (n0 :: rest) d g) {u z y : ℕ}
    (hu : u ∉ n0 :: rest) (hz : z ∉ u :: n0 :: rest) (hy : y ∉ z :: u :: n0 :: rest)
    (hdu : d u = 0) (hdz : d z = 0) (hdy : d y = 0) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) :
    ClassNet ι L (u :: n0 :: rest)
      (fun nm => if nm = u then L.period else if nm = n0 then d n0 + (L.period - 1) else d nm)
      (fun v => g v * oddFactor L r₀ (v n0) (v u)) := by
  have hp := L.toPeriodicLift.two_le_period
  have hun : u ≠ n0 := fun e => hu (e ▸ List.mem_cons_self)
  have hzu : z ≠ u := fun e => hz (e ▸ List.mem_cons_self)
  have hzn : z ≠ n0 := fun e => hz (by simp [e])
  have hzr : z ∉ rest := fun e => hz (by simp [e])
  have hyz : y ≠ z := fun e => hy (e ▸ List.mem_cons_self)
  have hyu : y ≠ u := fun e => hy (by simp [e])
  have hyn : y ≠ n0 := fun e => hy (by simp [e])
  have s1 := H.prepend hu hdu
  have s2 := s1.edge (L.period - 1)
  have s3 := s2.prepend (u := z) hz (by simp [addDeg, hzu, hzn, hdz])
  have s4 := s3.edge 1
  have s5 := SymPlGH.Evaluation.Ordinary.ClassNet.loops hdiag (x := z) (y := y)
    (rest := u :: n0 :: rest) hy ((L.period - r₀ - 1) / 2) s4
    (by simp [addDeg, hyz, hyu, hyn, hdy])
  have s6 := s5.hide_moment
  have hk : 1 + 2 * ((L.period - r₀ - 1) / 2) = L.period - r₀ := by
    obtain ⟨t, rfl⟩ := hr₀
    have hev : 2 ∣ L.period := (lift_period_even L).two_dvd
    obtain ⟨m, hm⟩ := hev
    omega
  refine (s6.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · have hloc : ∀ a, g (Function.update v z a) = g v := fun a =>
      H.local' _ _ fun nm hnm => by
        have : nm ≠ z := fun e => hz (by rw [← e]; exact List.mem_cons_of_mem _ hnm)
        rw [Function.update_of_ne this]
    simp only [ite_true, addDeg, hzu, hzn, hdz, ite_false, add_zero, zero_add, hk,
      Function.update_self, Function.update_of_ne (Ne.symm hzu),
      Function.update_of_ne (Ne.symm hzn), hloc, pow_one]
    rw [oddFactor, lift_core_pow_pred, lift_core_symm L (v u) (v n0), Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [liftMoment_complement L hrh₀.le, lift_core_symm L a (v u)]
    ring
  · simp only [addDeg]
    rcases List.mem_cons.mp hnm with rfl | hnm'
    · simp only [Ne.symm hzu, hun, hdu, ite_true, ite_false]
      omega
    · rcases List.mem_cons.mp hnm' with rfl | hnm''
      · simp only [Ne.symm hzn, Ne.symm hun, ite_true, ite_false]
        omega
      · have h1 : nm ≠ u := fun e => hu (by simp [← e, hnm''])
        have h2 : nm ≠ n0 := by
          intro e; subst e
          exact (List.nodup_cons.mp H.nodup).1 hnm''
        have h3 : nm ≠ z := fun e => hzr (e ▸ hnm'')
        simp only [h1, h2, h3, ite_false]
        omega

variable (L) in
private theorem liftMoment_add_period' {r : ℕ} (hrh : r < L.period) (a : Fin L.order) :
    liftMoment L a (r + L.period) = liftMoment L a r := by
  rw [← liftMoment_mod L (lift_rowPhase_pow_period L) a (r + L.period), Nat.add_mod_right,
    Nat.mod_eq_of_lt hrh]

/-- **A reversed leg read through the conjugate of the odd wire**: as `ClassNet.odd_leg`, with an edge
between `u` and `n₀` and a conjugate edge to the inner vertex, closed at degree `h + r₀`. -/
theorem ClassNet.rev_leg (hdiag : ∀ a, L.core a a = 1) {n0 : ℕ} {rest : List ℕ} {d : ℕ → ℕ}
    {g : (ℕ → Fin L.order) → ℂ} (H : ClassNet ι L (n0 :: rest) d g) {u z y : ℕ}
    (hu : u ∉ n0 :: rest) (hz : z ∉ u :: n0 :: rest) (hy : y ∉ z :: u :: n0 :: rest)
    (hdu : d u = 0) (hdz : d z = 0) (hdy : d y = 0) {r₀ : ℕ} (hr₀ : Odd r₀) (hrh₀ : r₀ < L.period) :
    ClassNet ι L (u :: n0 :: rest)
      (fun nm => if nm = u then L.period else if nm = n0 then d n0 + 1 else d nm)
      (fun v => g v * revFactor L r₀ (v n0) (v u)) := by
  have hp := L.toPeriodicLift.two_le_period
  have hun : u ≠ n0 := fun e => hu (e ▸ List.mem_cons_self)
  have hzu : z ≠ u := fun e => hz (e ▸ List.mem_cons_self)
  have hzn : z ≠ n0 := fun e => hz (by simp [e])
  have hzr : z ∉ rest := fun e => hz (by simp [e])
  have hyz : y ≠ z := fun e => hy (e ▸ List.mem_cons_self)
  have hyu : y ≠ u := fun e => hy (by simp [e])
  have hyn : y ≠ n0 := fun e => hy (by simp [e])
  have s1 := H.prepend hu hdu
  have s2 := s1.edge 1
  have s3 := s2.prepend (u := z) hz (by simp [addDeg, hzu, hzn, hdz])
  have s4 := s3.edge (L.period - 1)
  have s5 := SymPlGH.Evaluation.Ordinary.ClassNet.loops hdiag (x := z) (y := y)
    (rest := u :: n0 :: rest) hy ((r₀ + 1) / 2) s4
    (by simp [addDeg, hyz, hyu, hyn, hdy])
  have s6 := s5.hide_moment
  have hk : L.period - 1 + 2 * ((r₀ + 1) / 2) = r₀ + L.period := by
    obtain ⟨t, rfl⟩ := hr₀
    omega
  refine (s6.congr fun v => ?_).congr_deg fun nm hnm => ?_
  · have hloc : ∀ a, g (Function.update v z a) = g v := fun a =>
      H.local' _ _ fun nm hnm => by
        have : nm ≠ z := fun e => hz (by rw [← e]; exact List.mem_cons_of_mem _ hnm)
        rw [Function.update_of_ne this]
    simp only [ite_true, addDeg, hzu, hzn, hdz, ite_false, add_zero, zero_add, hk,
      Function.update_self, Function.update_of_ne (Ne.symm hzu),
      Function.update_of_ne (Ne.symm hzn), hloc, pow_one]
    rw [revFactor, oddFactor, star_mul', star_star, star_sum, lift_core_symm L (v u) (v n0),
      Finset.mul_sum, Finset.mul_sum]
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [liftMoment_add_period' L hrh₀, lift_core_pow_pred, lift_core_symm L a (v u), star_mul', star_star]
    ring
  · simp only [addDeg]
    rcases List.mem_cons.mp hnm with rfl | hnm'
    · simp only [Ne.symm hzu, hun, hdu, ite_true, ite_false]
      omega
    · rcases List.mem_cons.mp hnm' with rfl | hnm''
      · simp only [Ne.symm hzn, Ne.symm hun, ite_true, ite_false]
      · have h1 : nm ≠ u := fun e => hu (by simp [← e, hnm''])
        have h2 : nm ≠ n0 := by
          intro e; subst e
          exact (List.nodup_cons.mp H.nodup).1 hnm''
        have h3 : nm ≠ z := fun e => hzr (e ▸ hnm'')
        simp only [h1, h2, h3, ite_false]
        omega

private theorem dvd_add_pred_of_mod_one {h dn : ℕ} (hp : 2 ≤ h) (hd : dn % h = 1) : h ∣ dn + (h - 1) := by
  refine (Nat.dvd_iff_mod_eq_zero ..).mpr ?_
  rw [Nat.add_mod, hd, Nat.mod_eq_of_lt (by omega : h - 1 < h), show 1 + (h - 1) = h by omega, Nat.mod_self]

private theorem dvd_add_one_of_mod_pred {h dn : ℕ} (hp : 2 ≤ h) (hd : dn % h = h - 1) : h ∣ dn + 1 := by
  refine (Nat.dvd_iff_mod_eq_zero ..).mpr ?_
  rw [Nat.add_mod, hd, Nat.mod_eq_of_lt (by omega : 1 < h), show h - 1 + 1 = h by omega, Nat.mod_self]

/-- The partners of the marks stay injective when the first mark gets the partner `B` and the others
partners from `B' > B` on. -/
private theorem inj_step {n0 B B' : ℕ} {pend' : List ℕ} {p' : ℕ → ℕ} (_hn0p : ∀ n ∈ pend', n ≠ n0)
    (hpB : ∀ n ∈ pend', B' ≤ p' n) (hpinj : ∀ n ∈ pend', ∀ m ∈ pend', p' n = p' m → n = m)
    (hB : B < B') : ∀ n ∈ n0 :: pend', ∀ m ∈ n0 :: pend',
      Function.update p' n0 B n = Function.update p' n0 B m → n = m := by
  intro n hn m hm hnm
  by_cases e1 : n = n0 <;> by_cases e2 : m = n0
  · rw [e1, e2]
  · have hm' : m ∈ pend' := (List.mem_cons.mp hm).resolve_left e2
    rw [e1, Function.update_self, Function.update_of_ne e2] at hnm
    have := hpB m hm'; omega
  · have hn' : n ∈ pend' := (List.mem_cons.mp hn).resolve_left e1
    rw [e2, Function.update_self, Function.update_of_ne e1] at hnm
    have := hpB n hn'; omega
  · have hn' : n ∈ pend' := (List.mem_cons.mp hn).resolve_left e1
    have hm' : m ∈ pend' := (List.mem_cons.mp hm).resolve_left e2
    rw [Function.update_of_ne e1, Function.update_of_ne e2] at hnm
    exact hpinj n hn' m hm' hnm

variable (L) in
/-- The factor of a leg of degree class `cls` read through the odd wire (`1` for a neutral leg). -/
def legFactor (r₀ cls : ℕ) (a a' : Fin L.order) : ℂ :=
  if cls = 1 then oddFactor L r₀ a a' else if cls = L.period - 1 then revFactor L r₀ a a' else 1

/-- **Reading the legs of a typed network one after the other.** The marks of `pend` (of degree
classes `0`, `1` or `-1`) are read through the odd wire, those of `done` are neutral; every name from
`B` on is fresh. The result is a network all of whose marks are neutral, containing the old marks and a
new leg `p n ≥ B` at each mark `n` of class `±1`, whose class value is the old one times the factors of
the legs. -/
theorem ClassNet.read_legs (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hr₀ : Odd r₀)
    (hrh₀ : r₀ < L.period) :
    ∀ (pend done : List ℕ) (d : ℕ → ℕ) (g : (ℕ → Fin L.order) → ℂ) (B : ℕ),
      ClassNet ι L (pend ++ done) d g →
      (∀ n ∈ pend, d n % L.period = 0 ∨ d n % L.period = 1 ∨ d n % L.period = L.period - 1) →
      (∀ n ∈ done, L.period ∣ d n) → (∀ nm ∈ pend ++ done, nm < B) → (∀ nm, B ≤ nm → d nm = 0) →
      ∃ (w' : List ℕ) (d' : ℕ → ℕ) (p : ℕ → ℕ),
        (∀ n ∈ w', L.period ∣ d' n) ∧ (∀ n ∈ pend ++ done, n ∈ w') ∧ (∀ n ∈ pend, B ≤ p n) ∧
        (∀ n ∈ pend, ∀ m ∈ pend, p n = p m → n = m) ∧ (∀ n ∈ pend, d n % L.period ≠ 0 → p n ∈ w') ∧
        ClassNet ι L w' d'
          (fun v => g v * (pend.map fun n => legFactor L r₀ (d n % L.period) (v n) (v (p n))).prod)
  | [], done, d, g, B, H, _, hdone, _, _ =>
    ⟨done, d, id, hdone, fun n hn => by simpa using hn, by simp, by simp, by simp,
      H.congr fun v => by simp⟩
  | n0 :: pend', done, d, g, B, H, hcls, hdone, hlt, hzero => by
    have hp := L.toPeriodicLift.two_le_period
    have hnd := H.nodup
    have hn0 : n0 ∉ pend' ++ done := (List.nodup_cons.mp (by simpa using hnd)).1
    have hlt' : ∀ nm ∈ n0 :: (pend' ++ done), nm < B := fun nm hnm => hlt nm (by simpa using hnm)
    have H' : ClassNet ι L (n0 :: (pend' ++ done)) d g := by simpa using H
    have hcls' : ∀ n ∈ pend', d n % L.period = 0 ∨ d n % L.period = 1 ∨
        d n % L.period = L.period - 1 := fun n hn => hcls n (List.mem_cons_of_mem _ hn)
    have hn0p : ∀ n ∈ pend', n ≠ n0 := fun n hn e => hn0 (e ▸ List.mem_append_left _ hn)
    by_cases c1 : d n0 % L.period = 1
    · -- a leg of class `1`
      have hu : B ∉ n0 :: (pend' ++ done) := fun h => lt_irrefl _ (hlt' _ h)
      have hz : B + 1 ∉ B :: n0 :: (pend' ++ done) := by
        intro h; rcases List.mem_cons.mp h with h | h
        · omega
        · exact absurd (hlt' _ h) (by omega)
      have hy : B + 2 ∉ (B + 1) :: B :: n0 :: (pend' ++ done) := by
        intro h; rcases List.mem_cons.mp h with h | h
        · omega
        rcases List.mem_cons.mp h with h | h
        · omega
        · exact absurd (hlt' _ h) (by omega)
      have s := ClassNet.odd_leg hdiag H' hu hz hy (hzero _ le_rfl) (hzero _ (by omega)) (hzero _ (by omega))
        hr₀ hrh₀
      have s2 := s.rotate.rotate
      have e : ((n0 :: (pend' ++ done)) ++ [B]).tail ++ [n0] = pend' ++ (done ++ [B, n0]) := by simp
      set dn : ℕ → ℕ := fun nm => if nm = B then L.period else if nm = n0 then d n0 + (L.period - 1)
        else d nm with hdn
      have s3 : ClassNet ι L (pend' ++ (done ++ [B, n0])) dn
          (fun v => g v * oddFactor L r₀ (v n0) (v B)) := by
        exact (by simp : ((pend' ++ done) ++ [B]) ++ [n0] = pend' ++ (done ++ [B, n0])) ▸ s2
      have hdn_eq : ∀ nm, nm ≠ B → nm ≠ n0 → dn nm = d nm := fun nm h1 h2 => by simp [hdn, h1, h2]
      obtain ⟨w', d', p', hw', hsub, hpB, hpinj, hpmem, hnet⟩ :=
        ClassNet.read_legs hdiag hr₀ hrh₀ pend' (done ++ [B, n0]) dn _ (B + 3) s3
          (fun n hn => by
            rw [hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega) (hn0p n hn)]
            exact hcls' n hn)
          (fun n hn => by
            rcases List.mem_append.mp hn with hn | hn
            · rw [hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega)
                (fun e => hn0 (by simp [← e, hn]))]
              exact hdone n hn
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl
              · simp [hdn]
              · simp only [hdn, if_neg (show n ≠ B from fun e => by have := hlt' n (by simp); omega),
                  ite_true]
                exact dvd_add_pred_of_mod_one hp c1)
          (fun nm hnm => by
            rcases List.mem_append.mp hnm with h | h
            · have := hlt' nm (by simp [h]); omega
            rcases List.mem_append.mp h with h | h
            · have := hlt' nm (by simp [h]); omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl
              · omega
              · have := hlt' nm (by simp); omega)
          (fun nm hnm => by
            rw [hdn_eq nm (by omega) (fun e => by have := hlt' n0 (by simp); omega)]
            exact hzero nm (by omega))
      refine ⟨w', d', Function.update p' n0 B, hw', fun n hn => ?_, fun n hn => ?_, fun n hn m hm hnm => ?_,
        fun n hn _ => ?_, hnet.congr fun v => ?_⟩
      · rcases List.mem_append.mp hn with hn | hn
        · rcases List.mem_cons.mp hn with rfl | hn
          · exact hsub _ (by simp)
          · exact hsub _ (by simp [hn])
        · exact hsub _ (by simp [hn])
      · rcases List.mem_cons.mp hn with rfl | hn
        · simp
        · rw [Function.update_of_ne (hn0p n hn)]; have := hpB n hn; omega
      · exact inj_step hn0p hpB hpinj (by omega) n hn m hm hnm
      · rcases List.mem_cons.mp hn with rfl | hn
        · rw [Function.update_self]; exact hsub _ (by simp)
        · rw [Function.update_of_ne (hn0p n hn)]
          refine hpmem n hn ?_
          rwa [hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega) (hn0p n hn)]
      · simp only [List.map_cons, List.prod_cons, Function.update_self, legFactor, c1, ite_true]
        rw [mul_assoc]
        congr 2
        refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
        rw [Function.update_of_ne (hn0p n hn),
          hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega) (hn0p n hn)]
    by_cases c2 : d n0 % L.period = L.period - 1
    · -- a reversed leg
      have hu : B ∉ n0 :: (pend' ++ done) := fun h => lt_irrefl _ (hlt' _ h)
      have hz : B + 1 ∉ B :: n0 :: (pend' ++ done) := by
        intro h; rcases List.mem_cons.mp h with h | h
        · omega
        · exact absurd (hlt' _ h) (by omega)
      have hy : B + 2 ∉ (B + 1) :: B :: n0 :: (pend' ++ done) := by
        intro h; rcases List.mem_cons.mp h with h | h
        · omega
        rcases List.mem_cons.mp h with h | h
        · omega
        · exact absurd (hlt' _ h) (by omega)
      have s := ClassNet.rev_leg hdiag H' hu hz hy (hzero _ le_rfl) (hzero _ (by omega)) (hzero _ (by omega))
        hr₀ hrh₀
      have s2 := s.rotate.rotate
      set dn : ℕ → ℕ := fun nm => if nm = B then L.period else if nm = n0 then d n0 + 1
        else d nm with hdn
      have s3 : ClassNet ι L (pend' ++ (done ++ [B, n0])) dn
          (fun v => g v * revFactor L r₀ (v n0) (v B)) := by
        exact (by simp : ((pend' ++ done) ++ [B]) ++ [n0] = pend' ++ (done ++ [B, n0])) ▸ s2
      have hdn_eq : ∀ nm, nm ≠ B → nm ≠ n0 → dn nm = d nm := fun nm h1 h2 => by simp [hdn, h1, h2]
      obtain ⟨w', d', p', hw', hsub, hpB, hpinj, hpmem, hnet⟩ :=
        ClassNet.read_legs hdiag hr₀ hrh₀ pend' (done ++ [B, n0]) dn _ (B + 3) s3
          (fun n hn => by
            rw [hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega) (hn0p n hn)]
            exact hcls' n hn)
          (fun n hn => by
            rcases List.mem_append.mp hn with hn | hn
            · rw [hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega)
                (fun e => hn0 (by simp [← e, hn]))]
              exact hdone n hn
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
              rcases hn with rfl | rfl
              · simp [hdn]
              · simp only [hdn, if_neg (show n ≠ B from fun e => by have := hlt' n (by simp); omega),
                  ite_true]
                exact dvd_add_one_of_mod_pred hp c2)
          (fun nm hnm => by
            rcases List.mem_append.mp hnm with h | h
            · have := hlt' nm (by simp [h]); omega
            rcases List.mem_append.mp h with h | h
            · have := hlt' nm (by simp [h]); omega
            · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
              rcases h with rfl | rfl
              · omega
              · have := hlt' nm (by simp); omega)
          (fun nm hnm => by
            rw [hdn_eq nm (by omega) (fun e => by have := hlt' n0 (by simp); omega)]
            exact hzero nm (by omega))
      refine ⟨w', d', Function.update p' n0 B, hw', fun n hn => ?_, fun n hn => ?_, fun n hn m hm hnm => ?_,
        fun n hn _ => ?_, hnet.congr fun v => ?_⟩
      · rcases List.mem_append.mp hn with hn | hn
        · rcases List.mem_cons.mp hn with rfl | hn
          · exact hsub _ (by simp)
          · exact hsub _ (by simp [hn])
        · exact hsub _ (by simp [hn])
      · rcases List.mem_cons.mp hn with rfl | hn
        · simp
        · rw [Function.update_of_ne (hn0p n hn)]; have := hpB n hn; omega
      · exact inj_step hn0p hpB hpinj (by omega) n hn m hm hnm
      · rcases List.mem_cons.mp hn with rfl | hn
        · rw [Function.update_self]; exact hsub _ (by simp)
        · rw [Function.update_of_ne (hn0p n hn)]
          refine hpmem n hn ?_
          rwa [hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega) (hn0p n hn)]
      · have hne1 : L.period - 1 ≠ 1 := fun e => c1 (c2.trans e)
        simp only [List.map_cons, List.prod_cons, Function.update_self, legFactor, c2, hne1, ite_true,
          ite_false]
        rw [mul_assoc]
        congr 2
        refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
        rw [Function.update_of_ne (hn0p n hn),
          hdn_eq n (fun e => by have := hlt' n (by simp [hn]); omega) (hn0p n hn)]
    -- a neutral leg
    have c0 : d n0 % L.period = 0 := by
      rcases hcls n0 List.mem_cons_self with h | h | h
      · exact h
      · exact absurd h c1
      · exact absurd h c2
    have s3 : ClassNet ι L (pend' ++ (done ++ [n0])) d g := by
      have := H'.rotate; simpa using this
    obtain ⟨w', d', p', hw', hsub, hpB, hpinj, hpmem, hnet⟩ :=
      ClassNet.read_legs hdiag hr₀ hrh₀ pend' (done ++ [n0]) d g (B + 1) s3 hcls'
        (fun n hn => by
          rcases List.mem_append.mp hn with hn | hn
          · exact hdone n hn
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at hn
            subst hn
            exact (Nat.dvd_iff_mod_eq_zero ..).mpr c0)
        (fun nm hnm => by
          rcases List.mem_append.mp hnm with h | h
          · have := hlt' nm (by simp [h]); omega
          rcases List.mem_append.mp h with h | h
          · have := hlt' nm (by simp [h]); omega
          · simp only [List.mem_cons, List.not_mem_nil, or_false] at h
            subst h; have := hlt' nm (by simp); omega)
        (fun nm hnm => hzero nm (by omega))
    have h10 : (0 : ℕ) ≠ 1 := by decide
    have h0p : (0 : ℕ) ≠ L.period - 1 := by omega
    refine ⟨w', d', Function.update p' n0 B, hw', fun n hn => ?_, fun n hn => ?_, fun n hn m hm hnm => ?_,
      fun n hn hne => ?_, hnet.congr fun v => ?_⟩
    · rcases List.mem_append.mp hn with hn | hn
      · rcases List.mem_cons.mp hn with rfl | hn
        · exact hsub _ (by simp)
        · exact hsub _ (by simp [hn])
      · exact hsub _ (by simp [hn])
    · rcases List.mem_cons.mp hn with rfl | hn
      · simp
      · rw [Function.update_of_ne (hn0p n hn)]; have := hpB n hn; omega
    · exact inj_step hn0p hpB hpinj (by omega) n hn m hm hnm
    · rcases List.mem_cons.mp hn with rfl | hn
      · exact absurd c0 hne
      · rw [Function.update_of_ne (hn0p n hn)]; exact hpmem n hn hne
    · simp only [List.map_cons, List.prod_cons, legFactor, c0, h10, h0p, ite_false, one_mul]
      congr 1
      refine congrArg List.prod (List.map_congr_left fun n hn => ?_)
      rw [Function.update_of_ne (hn0p n hn)]

private theorem le_foldr_max : ∀ (w : List ℕ) (nm : ℕ), nm ∈ w → nm ≤ w.foldr max 0
  | [], _, h => by simp at h
  | a :: t, nm, h => by
    simp only [List.foldr_cons]
    rcases List.mem_cons.mp h with rfl | h
    · exact le_max_left _ _
    · exact le_trans (le_foldr_max t nm h) (le_max_right _ _)

/-- **Every typed tensor read through the odd wire is a class tensor.** For a realized class network
whose marks have degrees of class `0`, `1` or `-1` modulo the period, reading every leg of class `1`
through the odd wire and every reversed leg through its conjugate gives a network all of whose marks are
neutral: it has the old marks and, at each mark `n` of class `±1`, a new mark `p n` (distinct, and not
among the old marks), and its class value is the old one times the factors of the legs. Its class value
is therefore a class tensor. -/
theorem ClassNet.typed_reading (hdiag : ∀ a, L.core a a = 1) {r₀ : ℕ} (hr₀ : Odd r₀)
    (hrh₀ : r₀ < L.period) {w : List ℕ} {d : ℕ → ℕ} {g : (ℕ → Fin L.order) → ℂ}
    (H : ClassNet ι L w d g)
    (htyped : ∀ n ∈ w, d n % L.period = 0 ∨ d n % L.period = 1 ∨ d n % L.period = L.period - 1) :
    ∃ (w' : List ℕ) (d' : ℕ → ℕ) (p : ℕ → ℕ),
      (∀ n ∈ w', L.period ∣ d' n) ∧ (∀ n ∈ w, n ∈ w') ∧ (∀ n ∈ w, p n ∉ w) ∧
      (∀ n ∈ w, ∀ m ∈ w, p n = p m → n = m) ∧ (∀ n ∈ w, d n % L.period ≠ 0 → p n ∈ w') ∧
      ClassNet ι L w' d'
        (fun v => g v * (w.map fun n => legFactor L r₀ (d n % L.period) (v n) (v (p n))).prod) ∧
      (fun y => g (namesOf L w' y) *
          (w.map fun n => legFactor L r₀ (d n % L.period) (namesOf L w' y n)
            (namesOf L w' y (p n))).prod) ∈ (classLibrary L).values w'.length := by
  classical
  set B := w.foldr max 0 + 1 with hB
  have hlt : ∀ nm ∈ w, nm < B := by
    intro nm hnm
    have : nm ≤ w.foldr max 0 := le_foldr_max w nm hnm
    omega
  set d₀ : ℕ → ℕ := fun nm => if nm ∈ w then d nm else 0 with hd₀
  have H₀ : ClassNet ι L (w ++ []) d₀ g := by
    simpa using H.congr_deg fun nm hnm => by simp [hd₀, hnm]
  have hz : ∀ nm, B ≤ nm → d₀ nm = 0 := fun nm h => by
    simp only [hd₀]
    split_ifs with hm
    · exact absurd (hlt nm hm) (by omega)
    · rfl
  have heq : ∀ n ∈ w, d₀ n = d n := fun n hn => by simp [hd₀, hn]
  obtain ⟨w', d', p, hw', hsub, hpB, hpinj, hpmem, hnet⟩ :=
    ClassNet.read_legs hdiag hr₀ hrh₀ w [] d₀ g B H₀
      (fun n hn => by rw [heq n hn]; exact htyped n hn) (by simp)
      (fun nm hnm => hlt nm (by simpa using hnm)) hz
  have hnet' : ClassNet ι L w' d'
      (fun v => g v * (w.map fun n => legFactor L r₀ (d n % L.period) (v n) (v (p n))).prod) :=
    hnet.congr fun v => by
      congr 1
      exact congrArg List.prod (List.map_congr_left fun n hn => by rw [heq n hn])
  refine ⟨w', d', p, hw', fun n hn => hsub n (by simpa using hn),
    fun n hn h => absurd (hlt _ h) (by have := hpB n hn; omega), hpinj,
    fun n hn hne => hpmem n hn (by rwa [heq n hn]), hnet', ?_⟩
  exact ClassNet.mem_classLibrary L hnet' fun i => hw' _ (List.get_mem w' i)

end SymPlGH.Paper.PrintedFirstB2
