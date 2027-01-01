module

public import SymPlGH.Decision.Even.CertCpnMore
public import SymPlGH.Decision.Even.CertEntrance
public import SymPlGH.Decision.Branch.CycSatSpec

/-!
# The number of nonzero weights

The weights of the weighted Hadamard matrix of candidate data of the even case (Section 42.1) are listed by
multiplying the functions `f_d` until no new function appears. A weight at the degree `k` is a function on the `n`
labels with the values `0` and `2^t`-th roots of unity; the listed pairs `(k, f)` of a shore of the cyclic datum
carry the weight `x ↦ ζ^{f(x)}` (`patFun`, `0` where `f` has no exponent), `ζ = ζ_{2^t}`. The nonzero weights of
a shore are the pairs of a degree and a nonzero such function (`shoreWeights`), and `n_wt` is their number on the
two sides (`nWeights`).

When the listed pairs are normalized (degree below the modulus, exactly `n` exponents below `2^t`) and pairwise
different, as the saturation makes them from normalized generators (`saturate_nodup_normal`), distinct nonzero
listed pairs carry distinct nonzero weights, so the nonzero listed pairs of a shore number at most its nonzero
weights (`length_filter_le_card_shoreWeights`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Cert

open SymPlGH.Decision.Branch

/-- **The weight of a pattern**: the function on the `n` labels with the value `ζ_{2^t}^e` where the pattern has the
exponent `e`, and `0` elsewhere. -/
def patFun (t n : ℕ) (f : Pat) : Fin n → ℂ := fun x => patVal (zetaTwo t) f x.val

open Classical in
/-- **The nonzero weights of a shore**: the pairs of a degree and a nonzero weight of the listed pairs. -/
def shoreWeights (t n : ℕ) (L : List (ℕ × Pat)) : Finset (ℕ × (Fin n → ℂ)) :=
  ((L.map fun e => (e.1, patFun t n e.2)).filter fun e => e.2 ≠ 0).toFinset

/-- **The number `n_wt` of nonzero weights of the two sides** of a cyclic datum `(t, g, n, …)`. -/
def nWeights (d : CycCode) : ℕ :=
  (shoreWeights d.1 d.2.2.1 (shorePairs d false)).card + (shoreWeights d.1 d.2.2.1 (shorePairs d true)).card

/-! ### Normalized pairs carry distinct weights -/

theorem exists_some_of_patZero_false {f : Pat} (h : patZero f = false) :
    ∃ x < f.length, ∃ v, f.getD x none = some v := by
  unfold patZero at h
  rw [List.all_eq_false] at h
  obtain ⟨o, ho, hb⟩ := h
  rcases o with _ | v
  · exact absurd rfl hb
  · obtain ⟨x, hx, hxv⟩ := List.getElem_of_mem ho
    exact ⟨x, hx, v, by rw [List.getD_eq_getElem _ _ hx, hxv]⟩

theorem patFun_ne_zero {t n G : ℕ} {e : ℕ × Pat} (hn : NormalPair G (2 ^ t) n e) (hz : patZero e.2 = false) :
    patFun t n e.2 ≠ 0 := by
  obtain ⟨x, hx, v, hv⟩ := exists_some_of_patZero_false hz
  intro h0
  have h := congrFun h0 ⟨x, hn.2.1 ▸ hx⟩
  simp only [patFun, patVal, hv, Option.elim, Pi.zero_apply] at h
  exact pow_ne_zero v (Complex.exp_ne_zero _) h

theorem zetaTwo_pow_inj {t a b : ℕ} (ha : a < 2 ^ t) (hb : b < 2 ^ t) (h : zetaTwo t ^ a = zetaTwo t ^ b) :
    a = b := by
  have hp := zetaTwo_primitive t
  have e := hp.pow_inj ha hb h
  exact e

theorem eq_of_patFun_eq {t n G : ℕ} {e e' : ℕ × Pat} (hn : NormalPair G (2 ^ t) n e)
    (hn' : NormalPair G (2 ^ t) n e') (h : (e.1, patFun t n e.2) = (e'.1, patFun t n e'.2)) : e = e' := by
  have hG : 0 < G := Nat.zero_lt_of_lt hn.1
  have hM : 0 < 2 ^ t := Nat.two_pow_pos t
  obtain ⟨h1, h2⟩ := Prod.mk.inj h
  refine normalCode_injOn G (2 ^ t) n hG hM hn hn' ?_
  simp only [normalCode, Prod.mk.injEq]
  refine ⟨Fin.ext (congrArg (· % G) h1), funext fun x => ?_⟩
  have hx := congrFun h2 x
  simp only [patFun, patVal] at hx
  have hz : zetaTwo t ≠ 0 := (zetaTwo_primitive t).ne_zero (Nat.two_pow_pos t).ne'
  rcases e1 : e.2.getD x none with _ | u <;> rcases e2 : e'.2.getD x none with _ | v
  · rfl
  · simp only [e1, e2, Option.elim] at hx
    exact absurd hx.symm (pow_ne_zero v hz)
  · simp only [e1, e2, Option.elim] at hx
    exact absurd hx (pow_ne_zero u hz)
  · simp only [e1, e2, Option.elim] at hx
    rw [zetaTwo_pow_inj (hn.2.2 x u e1) (hn'.2.2 x v e2) hx]

/-- **The nonzero listed pairs of a shore number at most its nonzero weights**, when the listed pairs are pairwise
different and the nonzero ones are normalized. -/
theorem length_filter_le_card_shoreWeights {t n G : ℕ} {L : List (ℕ × Pat)} (hnd : L.Nodup)
    (hnorm : ∀ e ∈ L, patZero e.2 = false → NormalPair G (2 ^ t) n e) :
    (L.filter fun e => !patZero e.2).length ≤ (shoreWeights t n L).card := by
  classical
  set Fl := L.filter fun e => !patZero e.2 with hFl
  have hmem : ∀ e ∈ Fl, e ∈ L ∧ patZero e.2 = false := fun e he => by
    rw [hFl, List.mem_filter, Bool.not_eq_true'] at he
    exact he
  have hinj : ∀ e ∈ Fl, ∀ e' ∈ Fl, (fun e : ℕ × Pat => (e.1, patFun t n e.2)) e =
      (fun e : ℕ × Pat => (e.1, patFun t n e.2)) e' → e = e' := fun e he e' he' h =>
    eq_of_patFun_eq (hnorm e (hmem e he).1 (hmem e he).2) (hnorm e' (hmem e' he').1 (hmem e' he').2) h
  have hnd' : (Fl.map fun e : ℕ × Pat => (e.1, patFun t n e.2)).Nodup :=
    (hnd.filter _).map_on hinj
  calc Fl.length = (Fl.map fun e : ℕ × Pat => (e.1, patFun t n e.2)).length := (List.length_map _).symm
    _ = (Fl.map fun e : ℕ × Pat => (e.1, patFun t n e.2)).toFinset.card :=
        (List.toFinset_card_of_nodup hnd').symm
    _ ≤ (shoreWeights t n L).card := by
        refine Finset.card_le_card fun p hp => ?_
        rw [List.mem_toFinset, List.mem_map] at hp
        obtain ⟨e, he, rfl⟩ := hp
        unfold shoreWeights
        rw [List.mem_toFinset, List.mem_filter, List.mem_map]
        exact ⟨⟨e, (hmem e he).1, rfl⟩, decide_eq_true
          (patFun_ne_zero (hnorm e (hmem e he).1 (hmem e he).2) (hmem e he).2)⟩

/-! ### The saturation keeps the pairs different and normalized -/

theorem nodup_insertNew {S : List (ℕ × Pat)} (hS : S.Nodup) (a : ℕ × Pat) : (insertNew S a).Nodup := by
  unfold insertNew
  split
  · rename_i h
    refine List.nodup_append.2 ⟨hS, List.nodup_singleton a, fun x hx y hy => ?_⟩
    rw [List.mem_singleton] at hy
    subst hy
    intro e
    subst e
    have := (List.all_eq_true.1 h) x hx
    simp at this
  · exact hS

/-- The invariant of the saturation: pairwise different, the nonzero pairs normalized. -/
def SatGood (G M n : ℕ) (S : List (ℕ × Pat)) : Prop :=
  S.Nodup ∧ ∀ e ∈ S, patZero e.2 = false → NormalPair G M n e

theorem satGood_insertNew {G M n : ℕ} {S : List (ℕ × Pat)} (hS : SatGood G M n S) {a : ℕ × Pat}
    (ha : patZero a.2 = false → NormalPair G M n a) : SatGood G M n (insertNew S a) :=
  ⟨nodup_insertNew hS.1 a, fun e he => by
    rcases mem_insertNew he with he | rfl
    · exact hS.2 e he
    · exact ha⟩

theorem satGood_satStep {G M n : ℕ} (hG : 0 < G) (hM : 0 < M) {S : List (ℕ × Pat)} (hS : SatGood G M n S) :
    SatGood G M n (satStep G M n S) :=
  foldl_induction (SatGood G M n) _ S S hS fun acc a _ hacc =>
    foldl_induction (SatGood G M n) _ S acc hacc fun _ b _ hacc' =>
      satGood_insertNew hacc' fun _ => normalPair_pairMul G M n hG hM a b

/-- **The saturation of normalized generators is pairwise different and normalized** at its nonzero pairs. -/
theorem saturate_nodup_normal {G M n : ℕ} (hG : 0 < G) (hM : 0 < M) {gens : List (ℕ × Pat)}
    (hgens : ∀ g ∈ gens, patZero g.2 = false → NormalPair G M n g) : SatGood G M n (saturate G M n gens) := by
  rw [saturate_eq]
  refine iterate_induction (SatGood G M n) _ (fun S hS => satGood_satStep hG hM hS) _ _ ?_
  refine foldl_induction (SatGood G M n) _ gens [(0, onePat n)] ⟨List.nodup_singleton _, fun e he _ => ?_⟩
    fun acc g hg hacc => satGood_insertNew hacc (hgens g hg)
  rw [List.mem_singleton] at he
  subst he
  refine ⟨hG, by simp [onePat], fun x v hv => ?_⟩
  simp only [onePat, List.getD_eq_getElem?_getD, List.getElem?_map] at hv
  rcases hr : (List.range n)[x]? with _ | y <;> rw [hr] at hv <;> simp at hv
  omega

end SymPlGH.Decision.Even.Cert
