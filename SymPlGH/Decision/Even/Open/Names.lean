module

public import SymPlGH.Decision.Even.Open.CTree

/-!
# Sums over named variables

The value of an open state is a sum over the assignments of named variables (`sumVars`): the colours of the corner
names and the indices of the legs. This file collects the rules for such sums:

* `sumVars_congr_on`: two integrands agreeing on the visited assignments have the same sum;
* `sumVars_perm`: the order of the names does not matter;
* `sumVars_fin_sum`, `sumVars_update_comm`: sums commute, and an update of the base at a name outside the list moves
  into the integrand;
* `assign`, `sumVars_eq_sumOver`: the sum over the names of a word is the sum over the assignments of the word
  (`sumOver`), the names read by `assign`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Open

open SymPlGH.Record.Direct SymPlGH SymPlGH.NativeOwner
open scoped BigOperators

/-- The assignments visited by `sumVars range ns F base`: in range on the names `ns`, the base elsewhere. -/
def Visits (range : ℕ → ℕ) (ns : List ℕ) (base ℓ : ℕ → ℕ) : Prop :=
  (∀ n ∈ ns, ℓ n < range n) ∧ ∀ n, n ∉ ns → ℓ n = base n

/-- Visiting the names with `n` set to a colour in range visits `n` followed by the names. -/
theorem visits_update (range : ℕ → ℕ) {n : ℕ} {ns : List ℕ} {base ℓ : ℕ → ℕ} (a : ℕ) (ha : a < range n)
    (h : Visits range ns (Function.update base n a) ℓ) : Visits range (n :: ns) base ℓ := by
  refine ⟨fun m hm => ?_, fun m hm => ?_⟩
  · rcases List.mem_cons.mp hm with rfl | hm
    · by_cases hmn : m ∈ ns
      · exact h.1 m hmn
      · rw [h.2 m hmn, Function.update_self]; exact ha
    · exact h.1 m hm
  · have h1 : m ≠ n := fun e => hm (e ▸ List.mem_cons_self)
    have h2 : m ∉ ns := fun e => hm (List.mem_cons_of_mem _ e)
    rw [h.2 m h2, Function.update_of_ne h1]

/-- **Congruence on the visited assignments.** -/
theorem sumVars_congr_on (range : ℕ → ℕ) :
    ∀ (ns : List ℕ) (F G : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      (∀ ℓ, Visits range ns base ℓ → F ℓ = G ℓ) → sumVars range ns F base = sumVars range ns G base
  | [], F, G, base, h => h base ⟨fun _ h => absurd h List.not_mem_nil, fun _ _ => rfl⟩
  | n :: ns, F, G, base, h => by
      simp only [sumVars]
      exact Finset.sum_congr rfl fun a _ =>
        sumVars_congr_on range ns F G _ fun ℓ hv => h ℓ (visits_update range a.val a.isLt hv)

/-- An update of the base at a name outside the list commutes with the sum. -/
theorem sumVars_update_comm (range : ℕ → ℕ) (k c : ℕ) :
    ∀ (ns : List ℕ), k ∉ ns → ∀ (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range ns F (Function.update base k c) = sumVars range ns (fun ℓ => F (Function.update ℓ k c)) base
  | [], _, F, base => rfl
  | n :: ns, hk, F, base => by
      have hkn : k ≠ n := fun e => hk (e ▸ List.mem_cons_self)
      have hks : k ∉ ns := fun e => hk (List.mem_cons_of_mem _ e)
      simp only [sumVars]
      refine Finset.sum_congr rfl fun a _ => ?_
      rw [← sumVars_update_comm range k c ns hks F, Function.update_comm hkn]

/-- Two names of a list can be exchanged. -/
theorem sumVars_swap (range : ℕ → ℕ) (n m : ℕ) (hnm : n ≠ m) (ns : List ℕ) (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ) :
    sumVars range (n :: m :: ns) F base = sumVars range (m :: n :: ns) F base := by
  simp only [sumVars]
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun b _ => Finset.sum_congr rfl fun a _ => by rw [Function.update_comm hnm]

/-- **The order of the names does not matter.** -/
theorem sumVars_perm (range : ℕ → ℕ) {ns ms : List ℕ} (h : ns.Perm ms) :
    ns.Nodup → ∀ (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ), sumVars range ns F base = sumVars range ms F base := by
  induction h with
  | nil => intro _ F base; rfl
  | cons x _ ih =>
      intro hn F base
      simp only [sumVars]
      exact Finset.sum_congr rfl fun a _ => ih (List.nodup_cons.mp hn).2 F _
  | swap x y l =>
      intro hn F base
      have hxy : y ≠ x := fun e => (List.nodup_cons.mp hn).1 (e ▸ List.mem_cons_self)
      exact sumVars_swap range y x hxy l F base
  | trans h₁ _ ih₁ ih₂ =>
      intro hn F base
      rw [ih₁ hn F base, ih₂ (h₁.nodup_iff.mp hn) F base]

/-- A finite sum moves out of the sum over the names. -/
theorem sumVars_fin_sum (range : ℕ → ℕ) {m : ℕ} :
    ∀ (ns : List ℕ) (F : Fin m → (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range ns (fun ℓ => ∑ i : Fin m, F i ℓ) base = ∑ i : Fin m, sumVars range ns (F i) base
  | [], F, base => rfl
  | n :: ns, F, base => by
      simp only [sumVars]
      rw [Finset.sum_comm]
      exact Finset.sum_congr rfl fun a _ => sumVars_fin_sum range ns F _

/-- A constant factor moves out of the sum on the right. -/
theorem sumVars_mul_right (range : ℕ → ℕ) (c : ℂ) :
    ∀ (ns : List ℕ) (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars range ns (fun ℓ => F ℓ * c) base = sumVars range ns F base * c
  | [], F, base => rfl
  | n :: ns, F, base => by
      simp only [sumVars, sumVars_mul_right range c ns, Finset.sum_mul]

/-- **The assignment of the names `ns` by the indices `l`**, on top of `base`. -/
def assign (base : ℕ → ℕ) : List ℕ → List ℕ → ℕ → ℕ
  | [], _ => base
  | _, [] => base
  | n :: ns, a :: l => assign (Function.update base n a) ns l

/-- Assigning values to the names `ns` keeps the base value at every other name. -/
theorem assign_of_not_mem (base : ℕ → ℕ) {m : ℕ} :
    ∀ (ns l : List ℕ), m ∉ ns → assign base ns l m = base m
  | [], _, _ => rfl
  | _ :: _, [], _ => rfl
  | n :: ns, a :: l, hm => by
      have h1 : m ≠ n := fun e => hm (e ▸ List.mem_cons_self)
      have h2 : m ∉ ns := fun e => hm (List.mem_cons_of_mem _ e)
      simp only [assign]
      rw [assign_of_not_mem _ ns l h2, Function.update_of_ne h1]

/-- The names read back their indices. -/
theorem map_assign (base : ℕ → ℕ) :
    ∀ (ns l : List ℕ), ns.Nodup → l.length = ns.length → ns.map (assign base ns l) = l
  | [], [], _, _ => rfl
  | [], _ :: _, _, h => by simp at h
  | _ :: _, [], _, h => by simp at h
  | n :: ns, a :: l, hn, hl => by
      have hn' := List.nodup_cons.mp hn
      simp only [List.map_cons, assign]
      rw [map_assign _ ns l hn'.2 (by simpa using hl), assign_of_not_mem _ ns l hn'.1, Function.update_self]

/-- The sum depends on the ranges only at the listed names. -/
theorem sumVars_congr_range (r r' : ℕ → ℕ) :
    ∀ (ns : List ℕ), (∀ n ∈ ns, r n = r' n) → ∀ (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars r ns F base = sumVars r' ns F base
  | [], _, F, base => rfl
  | n :: ns, h, F, base => by
      simp only [sumVars]
      rw [h n List.mem_cons_self]
      exact Finset.sum_congr rfl fun a _ =>
        sumVars_congr_range r r' ns (fun m hm => h m (List.mem_cons_of_mem n hm)) F _

/-- **Sums over two sets of variables commute** (the colours and the indices). -/
theorem sumVars_sumVars_comm (r₁ r₂ : ℕ → ℕ) :
    ∀ (ns : List ℕ) (ms : List ℕ) (G : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (κ ℓ : ℕ → ℕ),
      sumVars r₁ ns (fun κ₁ => sumVars r₂ ms (fun ℓ₁ => G κ₁ ℓ₁) ℓ) κ =
        sumVars r₂ ms (fun ℓ₁ => sumVars r₁ ns (fun κ₁ => G κ₁ ℓ₁) κ) ℓ
  | [], ms, G, κ, ℓ => rfl
  | n :: ns, ms, G, κ, ℓ => by
      simp only [sumVars]
      rw [sumVars_fin_sum r₂ ms (fun a ℓ₁ => sumVars r₁ ns (fun κ₁ => G κ₁ ℓ₁) (Function.update κ n a.val))]
      exact Finset.sum_congr rfl fun a _ => sumVars_sumVars_comm r₁ r₂ ns ms G _ ℓ

/-- Sums over two disjoint lists of names commute. -/
theorem sumVars_disjoint_comm (r : ℕ → ℕ) (ns ms : List ℕ) (h : (ns ++ ms).Nodup) (F : (ℕ → ℕ) → ℂ)
    (base : ℕ → ℕ) :
    sumVars r ns (fun κ => sumVars r ms F κ) base = sumVars r ms (fun κ => sumVars r ns F κ) base := by
  rw [← sumVars_append, ← sumVars_append]
  exact sumVars_perm r List.perm_append_comm h F base

/-- **The surgery of a value**: the colours of the names `gone` leave the sum and new legs `new` enter it, when at
every visited assignment the sum over the colours of `gone` equals the sum over the indices of `new`. -/
theorem sumVars_surgery (q : ℕ) (ldim ldim' : ℕ → ℕ) (corners corners' gone legs new : List ℕ)
    (hperm : corners.Perm (gone ++ corners')) (hnd : corners.Nodup) (hld : ∀ n ∈ legs, ldim' n = ldim n)
    (I I' : (ℕ → ℕ) → (ℕ → ℕ) → ℂ) (base lbase : ℕ → ℕ)
    (hpt : ∀ κ ℓ, Visits (fun _ => q) corners' base κ → Visits ldim legs lbase ℓ →
      sumVars (fun _ => q) gone (fun κ₁ => I κ₁ ℓ) κ = sumVars ldim' new (I' κ) ℓ) :
    sumVars (fun _ => q) corners (fun κ => sumVars ldim legs (I κ) lbase) base =
      sumVars (fun _ => q) corners' (fun κ => sumVars ldim' (legs ++ new) (I' κ) lbase) base := by
  rw [sumVars_perm _ hperm hnd, sumVars_append,
    sumVars_disjoint_comm _ gone corners' (hperm.nodup_iff.mp hnd)]
  refine sumVars_congr_on _ corners' _ _ base fun κ hκ => ?_
  rw [sumVars_sumVars_comm, sumVars_append, sumVars_congr_range ldim' ldim legs hld]
  exact sumVars_congr_on _ legs _ _ lbase fun ℓ hℓ => hpt κ ℓ hκ hℓ

/-- **The sum over the names of a word is the sum over its assignments.** -/
theorem sumVars_eq_sumOver (dim : ℕ → ℕ) (ltr : ℕ → Letter) :
    ∀ (ns : List ℕ) (F : (ℕ → ℕ) → ℂ) (base : ℕ → ℕ),
      sumVars (fun n => dim (ltr n).1) ns F base = sumOver dim (ns.map ltr) (fun l => F (assign base ns l))
  | [], F, base => rfl
  | n :: ns, F, base => by
      simp only [sumVars, List.map_cons, sumOver, assign]
      exact Finset.sum_congr rfl fun a _ => sumVars_eq_sumOver dim ltr ns F _

end SymPlGH.Decision.Even.Open
