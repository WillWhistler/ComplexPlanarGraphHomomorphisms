module

public import Mathlib.Algebra.BigOperators.Ring.Finset
public import Mathlib.Data.Fintype.BigOperators
public import Mathlib.Data.ZMod.Defs
public import Mathlib.Algebra.Field.Basic
public import Mathlib.Algebra.BigOperators.Field
public import Mathlib.Tactic.Ring
public import Mathlib.Tactic.FieldSimp
public import Batteries.Control.ForInStep.Lemmas
public import Batteries.Control.Lemmas
public import Batteries.Data.BinomialHeap.Basic
public import Batteries.Data.List.Pairwise
public import Batteries.Data.UInt
public import Batteries.Lean.HashSet
public import Batteries.Lean.Meta.DiscrTree
public import Batteries.Lean.Meta.Inaccessible
public import Batteries.Lean.PersistentHashSet
public import Batteries.Linter.Misc
public import Batteries.Linter.Simp
public import Batteries.Tactic.Alias
public import Mathlib.Algebra.Ring.Semiconj
public import Mathlib.Control.Applicative
public import Mathlib.Data.Int.DivMod
public import Mathlib.Data.List.Enum
public import Mathlib.Data.List.Flatten
public import Mathlib.Logic.Embedding.Set
public import Mathlib.Tactic.AdaptationNote
public import Mathlib.Tactic.Basify.Attr
public import Mathlib.Tactic.TypeStar

/-!
# Orthogonal homogeneous decomposition of an even projection

See Section 17.

Over a field with a conjugation for which `∑ conj(v_i) v_i = 0` forces `v = 0`, a self-adjoint
idempotent matrix `R` whose entries join only indices of equal parity is a sum
`R = ∑_j u_j u_j^* / ⟨u_j, u_j⟩` of pairwise orthogonal homogeneous vectors in its range
(`exists_decomp`). One step takes a nonzero column `v = R e_b`, for which `⟨v, v⟩ = R_bb`, and passes
to `R - v v^* / ⟨v, v⟩`, which has one nonzero column less.
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace CornerBasis

open scoped BigOperators

variable {K : Type} [Field K] (conj : K →+* K) {n : ℕ}

/-- The inner product `⟨u, v⟩ = ∑ conj(u_i) v_i`. -/
def ip (u v : Fin n → K) : K := ∑ i, conj (u i) * v i

/-- An even orthogonal projection, entrywise. -/
structure IsProj (par : Fin n → ZMod 2) (R : Fin n → Fin n → K) : Prop where
  selfAdj : ∀ a b, R a b = conj (R b a)
  idem : ∀ a d, ∑ c, R a c * R c d = R a d
  even : ∀ a b, R a b ≠ 0 → par a = par b

/-- The orthogonal homogeneous decomposition of a projection, as a list of vectors with parities. -/
structure Decomp (par : Fin n → ZMod 2) (R : Fin n → Fin n → K) (l : List ((Fin n → K) × ZMod 2)) :
    Prop where
  ne : ∀ p ∈ l, ip conj p.1 p.1 ≠ 0
  pairwise : l.Pairwise fun p p' => ip conj p.1 p'.1 = 0
  homog : ∀ p ∈ l, ∀ s, p.1 s ≠ 0 → par s = p.2
  range : ∀ p ∈ l, ∀ a, ∑ c, R a c * p.1 c = p.1 a
  sum : ∀ a b, R a b = (l.map fun p => p.1 a * conj (p.1 b) / ip conj p.1 p.1).sum

/-- The nonzero columns. -/
noncomputable def cols (R : Fin n → Fin n → K) : Finset (Fin n) := by
  classical
  exact Finset.univ.filter fun b => ∃ a, R a b ≠ 0

/-- A column lies in the column set of `R` exactly when some entry in it is nonzero. -/
theorem mem_cols (R : Fin n → Fin n → K) (b : Fin n) : b ∈ cols R ↔ ∃ a, R a b ≠ 0 := by
  classical
  unfold cols
  simp

variable {conj}

/-- Over a field with a positive involution, every even projection has an orthogonal homogeneous
    decomposition (Theorem 15.22). -/
theorem exists_decomp (hinv : ∀ z, conj (conj z) = z)
    (hpos : ∀ v : Fin n → K, ip conj v v = 0 → v = 0) (par : Fin n → ZMod 2) :
    ∀ (c : ℕ) (R : Fin n → Fin n → K), (cols R).card = c → IsProj conj par R →
      ∃ l, Decomp conj par R l := by
  intro c
  induction c using Nat.strong_induction_on with
  | _ c ih =>
  intro R hc hR
  by_cases hz : cols R = ∅
  · refine ⟨[], ⟨by simp, List.Pairwise.nil, by simp, by simp, fun a b => ?_⟩⟩
    by_contra hne
    have : b ∈ cols R := (mem_cols R b).mpr ⟨a, hne⟩
    rw [hz] at this
    exact Finset.notMem_empty _ this
  obtain ⟨b, hb⟩ := Finset.nonempty_iff_ne_empty.mpr hz
  set v : Fin n → K := fun a => R a b with hv
  set N := ip conj v v with hN
  have hNR : N = R b b := by
    rw [hN, ip, ← hR.idem b b]
    refine Finset.sum_congr rfl fun a _ => ?_
    show conj (R a b) * R a b = R b a * R a b
    rw [hR.selfAdj b a]
  have hNconj : conj N = N := by rw [hNR, ← hR.selfAdj]
  have hvne : v ≠ 0 := by
    obtain ⟨a, ha⟩ := (mem_cols R b).mp hb
    intro h0
    exact ha (congrFun h0 a)
  have hN0 : N ≠ 0 := fun h0 => hvne (hpos v h0)
  have hRv : ∀ a, ∑ c, R a c * v c = v a := fun a => hR.idem a b
  have hvR : ∀ d, ∑ c, conj (v c) * R c d = conj (v d) := by
    intro d
    have h := hR.idem b d
    show ∑ c, conj (R c b) * R c d = conj (R d b)
    rw [← hR.selfAdj b d, ← h]
    exact Finset.sum_congr rfl fun c _ => by rw [← hR.selfAdj b c]
  set R' : Fin n → Fin n → K := fun a d => R a d - v a * conj (v d) / N with hR'
  have hR'proj : IsProj conj par R' := by
    refine ⟨fun a d => ?_, fun a d => ?_, fun a d h => ?_⟩
    · simp only [hR', map_sub, map_div₀, map_mul, hinv, hNconj]
      rw [← hR.selfAdj a d]
      ring
    · simp only [hR', sub_mul, mul_sub, Finset.sum_sub_distrib]
      have e1 : ∑ x, R a x * (v x * conj (v d) / N) = v a * conj (v d) / N := by
        rw [← hRv a, Finset.sum_mul, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      have e2 : ∑ x, v a * conj (v x) / N * R x d = v a * conj (v d) / N := by
        rw [← hvR d, Finset.mul_sum, Finset.sum_div]
        exact Finset.sum_congr rfl fun x _ => by ring
      have e3 : ∑ x, v a * conj (v x) / N * (v x * conj (v d) / N) = v a * conj (v d) / N := by
        have hs : ∑ x, conj (v x) * v x = N := rfl
        calc ∑ x, v a * conj (v x) / N * (v x * conj (v d) / N)
            = v a * conj (v d) / (N * N) * ∑ x, conj (v x) * v x := by
              rw [Finset.mul_sum]
              exact Finset.sum_congr rfl fun x _ => by ring
          _ = v a * conj (v d) / N := by
              rw [hs]
              field_simp
      rw [hR.idem, e1, e2, e3]
      ring
    · by_cases h1 : R a d = 0
      · have h2 : v a * conj (v d) ≠ 0 := by
          intro h0
          apply h
          simp only [hR', h1, h0, zero_div, sub_zero]
        have ha : R a b ≠ 0 := fun h0 => h2 (by rw [hv]; simp only; rw [h0, zero_mul])
        have hd : R d b ≠ 0 := fun h0 => h2 (by rw [hv]; simp only; rw [h0, map_zero, mul_zero])
        rw [hR.even a b ha, hR.even d b hd]
      · exact hR.even a d h1
  have hcols : cols R' ⊆ (cols R).erase b := by
    intro d hd
    obtain ⟨a, ha⟩ := (mem_cols R' d).mp hd
    refine Finset.mem_erase.mpr ⟨?_, ?_⟩
    · rintro rfl
      apply ha
      simp only [hR']
      rw [show conj (v d) = N by rw [hNconj.symm.trans (congrArg conj hNR)]]
      rw [mul_div_assoc, div_self hN0, mul_one, sub_self]
    · refine (mem_cols R d).mpr ?_
      by_contra hall
      simp only [not_exists, not_not] at hall
      apply ha
      have hvd : conj (v d) = 0 := by
        rw [hv]
        simp only
        rw [← hR.selfAdj b d, hall b]
      simp only [hR', hall a, hvd, mul_zero, zero_div, sub_zero]
  have hlt : (cols R').card < c := by
    rw [← hc]
    exact lt_of_le_of_lt (Finset.card_le_card hcols) (Finset.card_erase_lt_of_mem hb)
  obtain ⟨l', hl'⟩ := ih _ hlt R' rfl hR'proj
  have hR'v : ∀ d, ∑ a, conj (v a) * R' a d = 0 := by
    intro d
    simp only [hR', mul_sub, Finset.sum_sub_distrib]
    rw [hvR d]
    have hs : ∑ x, conj (v x) * v x = N := rfl
    have : ∑ a, conj (v a) * (v a * conj (v d) / N) = conj (v d) := by
      calc ∑ a, conj (v a) * (v a * conj (v d) / N) = conj (v d) / N * ∑ x, conj (v x) * v x := by
            rw [Finset.mul_sum]
            exact Finset.sum_congr rfl fun x _ => by ring
        _ = conj (v d) := by
            rw [hs]
            field_simp
    rw [this, sub_self]
  have horth : ∀ p ∈ l', ip conj v p.1 = 0 := by
    intro p hp
    have hr := hl'.range p hp
    calc ip conj v p.1 = ∑ a, conj (v a) * ∑ c, R' a c * p.1 c := by
          unfold ip
          exact Finset.sum_congr rfl fun a _ => by rw [hr a]
      _ = ∑ c, (∑ a, conj (v a) * R' a c) * p.1 c := by
          simp only [Finset.mul_sum, Finset.sum_mul]
          rw [Finset.sum_comm]
          exact Finset.sum_congr rfl fun c _ => Finset.sum_congr rfl fun a _ => by ring
      _ = 0 := by simp [hR'v]
  refine ⟨(v, par b) :: l', ⟨?_, ?_, ?_, ?_, ?_⟩⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hN0
    · exact hl'.ne p hp
  · exact List.Pairwise.cons (fun p hp => horth p hp) hl'.pairwise
  · intro p hp s hs
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hR.even s b hs
    · exact hl'.homog p hp s hs
  · intro p hp a
    rcases List.mem_cons.mp hp with rfl | hp
    · exact hRv a
    · have hr := hl'.range p hp a
      have hvp : ∑ c, conj (v c) * p.1 c = 0 := horth p hp
      calc ∑ c, R a c * p.1 c = ∑ c, R' a c * p.1 c + v a / N * ∑ c, conj (v c) * p.1 c := by
            rw [Finset.mul_sum, ← Finset.sum_add_distrib]
            exact Finset.sum_congr rfl fun c _ => by simp only [hR']; ring
        _ = p.1 a := by rw [hr, hvp, mul_zero, add_zero]
  · intro a d
    rw [List.map_cons, List.sum_cons, ← hl'.sum a d]
    simp only [hR']
    ring

end CornerBasis

end SymPlGH.Evaluation.Odd.Overlap
