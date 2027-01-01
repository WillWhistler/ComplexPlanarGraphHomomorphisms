module

public import SymPlGH.Decision.Compile.Bal.OddPal.Prog
public import SymPlGH.Decision.Compile.Bal.OddRows
public import SymPlGH.Decision.Loops.Retained
public import SymPlGH.Decision.Branch.CycSatSpec

/-!
# The number of generators of the cyclic palette and the size of the cyclic datum

See Section 44. The saturated pairs of a shore are distinct pairs of a tag below the modulus `G` of the
grades and a function on at most `n` labels with values in `{0} ∪ μ_M` (`nodup_saturate`, `saturate_inv`), so there
are at most `G (n + 1) (M + 1)^n` of them (`length_saturate_le`).

For a certificate whose moments are functions on at most `n ≤ q` labels with exponents below `2^t`
(`NormMoments`), at the period `h = 2^(t+1)`, the cyclic palette has at most `oddGensN q h` generators
(`length_oddGens_le`); if moreover its two-power table is an `n × n` table of exponents below `2^t` (`NormCExp`), the
cyclic datum has size at most `oddCycN q h` (`tyNorm_cycOf_le`). The number of leaves of a column table is bounded
by `oddLeafN` (Theorem 44.4: at most `(q!)^2` slot permutations of every leaf row).
-/

@[expose] public section

set_option autoImplicit false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open SymPlGH.Decision.Branch SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language
open SymPlGH.Decision.Compile.Bal.OddPal

/-! ### Normalized certificates -/

/-- **Normalized moments**: every listed two-power part `f_j` is a function on at most `n` labels with exponents below
`2^t`. -/
def NormMoments (w : PrimCert) : Prop :=
  ∀ k j f, (w.moments.getD k []).getD j none = some f → f.length ≤ w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t

/-- **A normalized two-power table**: at most `n` rows of at most `n` exponents below `2^t`. -/
def NormCExp (w : PrimCert) : Prop :=
  w.cExp.length ≤ w.n ∧ ∀ l ∈ w.cExp, l.length ≤ w.n ∧ ∀ v ∈ l, v < 2 ^ w.t

/-! ### The saturated pairs -/

/-- A tag below `G` and a function on at most `n` labels with values in `{0} ∪ μ_M`. -/
def SatPairOK (G M n : ℕ) (a : ℕ × Pat) : Prop := a.1 < G ∧ a.2.length ≤ n ∧ ∀ v, some v ∈ a.2 → v < M

/-- Inserting a new pair keeps a list without duplicates. -/
theorem nodup_insertNew {S : List (ℕ × Pat)} (hS : S.Nodup) (a : ℕ × Pat) : (insertNew S a).Nodup := by
  unfold insertNew
  split_ifs with h
  · have ha : a ∉ S := fun ha => by
      have := List.all_eq_true.1 h a ha
      simp at this
    rw [← List.concat_eq_append]
    exact List.Nodup.concat ha hS
  · exact hS

/-- Inserting a list of new pairs one by one keeps a list without duplicates. -/
theorem nodup_foldl_insertNew {β : Type} (f : β → ℕ × Pat) (L : List β) {acc : List (ℕ × Pat)}
    (h : acc.Nodup) : (L.foldl (fun acc b => insertNew acc (f b)) acc).Nodup :=
  foldl_induction (fun acc : List (ℕ × Pat) => acc.Nodup) _ L acc h fun _ b _ hacc => nodup_insertNew hacc (f b)

/-- One saturation step keeps a list without duplicates. -/
theorem nodup_satStep (G M n : ℕ) {S : List (ℕ × Pat)} (hS : S.Nodup) : (satStep G M n S).Nodup :=
  foldl_induction (fun acc : List (ℕ × Pat) => acc.Nodup) _ S S hS fun _ a _ hacc =>
    nodup_foldl_insertNew (fun b => pairMul G M n a b) S hacc

/-- The pair of the trivial pattern is within the bounds. -/
theorem satPairOK_one {G M n : ℕ} (hG : 0 < G) (hM : 0 < M) : SatPairOK G M n (0, onePat n) := by
  refine ⟨hG, by simp [onePat], fun v hv => ?_⟩
  simp only [onePat, List.mem_map, List.mem_range] at hv
  obtain ⟨_, -, hv⟩ := hv
  rw [← Option.some.inj hv]
  exact hM

/-- Every normal pair is within the bounds. -/
theorem satPairOK_of_normal {G M n : ℕ} {a : ℕ × Pat} (h : NormalPair G M n a) : SatPairOK G M n a := by
  refine ⟨h.1, h.2.1.le, fun v hv => ?_⟩
  obtain ⟨i, hi, he⟩ := List.mem_iff_getElem.1 hv
  exact h.2.2 i v (by rw [List.getD_eq_getElem _ _ hi, he])

/-- **The saturated pairs are pairs of a tag below `G` and a function with values in `{0} ∪ μ_M`** when the
generators are. -/
theorem saturate_inv {G M n : ℕ} (hG : 0 < G) (hM : 0 < M) {gens : List (ℕ × Pat)}
    (hgens : ∀ a ∈ gens, SatPairOK G M n a) : ∀ a ∈ saturate G M n gens, SatPairOK G M n a := by
  intro a ha
  rw [saturate_eq] at ha
  rcases iterate_mem_or_normal G M n hG hM _ _ a ha with h | h
  · rcases mem_satInit n h with rfl | h
    · exact satPairOK_one hG hM
    · exact hgens a h
  · exact satPairOK_of_normal h

/-- **The saturated pairs are distinct.** -/
theorem nodup_saturate (G M n : ℕ) (gens : List (ℕ × Pat)) : (saturate G M n gens).Nodup := by
  rw [saturate_eq]
  exact iterate_induction (fun S : List (ℕ × Pat) => S.Nodup) _ (fun S hS => nodup_satStep G M n hS) _ _
    (nodup_foldl_insertNew (fun b => b) gens (List.nodup_singleton _))

/-! ### Counting -/

/-- The values `{0} ∪ μ_M` by exponents. -/
def optVals (M : ℕ) : List (Option ℕ) := none :: (List.range M).map some

/-- The pairs of a tag below `G` and a function on at most `n` labels with values in `{0} ∪ μ_M`. -/
def pairsLe (G M n : ℕ) : List (ℕ × Pat) :=
  (List.range G).flatMap fun k => (listsLe (optVals M) n).map fun p => (k, p)

/-- Every pair within the bounds lies in the list of all bounded pairs. -/
theorem mem_pairsLe {G M n : ℕ} {a : ℕ × Pat} (h : SatPairOK G M n a) : a ∈ pairsLe G M n := by
  refine List.mem_flatMap.2 ⟨a.1, List.mem_range.2 h.1, List.mem_map.2 ⟨a.2, mem_listsLe _ n a.2 h.2.1
    fun o ho => ?_, rfl⟩⟩
  rcases o with _ | v
  · exact List.mem_cons_self
  · exact List.mem_cons_of_mem _ (List.mem_map.2 ⟨v, List.mem_range.2 (h.2.2 v ho), rfl⟩)

/-- The number of lists of length at most `k` over `L` is at most `(k + 1) |L|^k`. -/
theorem length_listsLe_le {α : Type} (L : List α) (hL : 1 ≤ L.length) :
    ∀ k : ℕ, (listsLe L k).length ≤ (k + 1) * L.length ^ k
  | 0 => by simp [listsLe]
  | k + 1 => by
    have ih := length_listsLe_le L hL k
    have e : (listsLe L (k + 1)).length = 1 + L.length * (listsLe L k).length := by
      show ([] :: L.flatMap fun x => (listsLe L k).map (x :: ·)).length = _
      simp only [List.length_cons, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate,
        smul_eq_mul]
      omega
    have h1 : 1 ≤ L.length ^ (k + 1) := Nat.one_le_pow _ _ hL
    have h2 : L.length * (listsLe L k).length ≤ (k + 1) * L.length ^ (k + 1) := by
      calc L.length * (listsLe L k).length ≤ L.length * ((k + 1) * L.length ^ k) := Nat.mul_le_mul_left _ ih
        _ = (k + 1) * L.length ^ (k + 1) := by rw [pow_succ]; ring
    rw [e]
    nlinarith

/-- The number of bounded pairs is `G` times the number of bounded patterns. -/
theorem length_pairsLe (G M n : ℕ) : (pairsLe G M n).length = G * (listsLe (optVals M) n).length := by
  simp only [pairsLe, List.length_flatMap, List.length_map, List.map_const', List.sum_replicate, smul_eq_mul,
    List.length_range]

/-- **At most `G (n + 1) (M + 1)^n` saturated pairs.** -/
theorem length_saturate_le {G M n : ℕ} (hG : 0 < G) (hM : 0 < M) {gens : List (ℕ × Pat)}
    (hgens : ∀ a ∈ gens, SatPairOK G M n a) : (saturate G M n gens).length ≤ G * ((n + 1) * (M + 1) ^ n) := by
  have hsub : saturate G M n gens ⊆ pairsLe G M n := fun a ha => mem_pairsLe (saturate_inv hG hM hgens a ha)
  have h1 := ((nodup_saturate G M n gens).subperm hsub).length_le
  rw [length_pairsLe] at h1
  have h2 := length_listsLe_le (optVals M) (by simp [optVals]) n
  simp only [optVals, List.length_cons, List.length_map, List.length_range] at h2
  exact h1.trans (Nat.mul_le_mul_left _ h2)

/-! ### The shores of a cyclic datum -/

/-- The grade modulus is at most `2^t`. -/
theorem gradeMod_le (coupon per t : ℕ) : gradeMod coupon per t ≤ 2 ^ t :=
  Nat.gcd_le_right _ (Nat.two_pow_pos t)

/-- Every shore generator built from bounded moments is within the bounds. -/
theorem satPairOK_shoreGens {g t n per : ℕ} {ms : List (Option Pat)} (hg : 0 < g)
    (hms : ∀ j f, ms.getD j none = some f → f.length ≤ n ∧ ∀ v, some v ∈ f → v < 2 ^ t) :
    ∀ a ∈ shoreGens g per ms, SatPairOK g (2 ^ t) n a := by
  intro a ha
  obtain ⟨j, -, rfl⟩ := List.mem_map.1 ha
  refine ⟨Nat.mod_lt _ hg, ?_⟩
  rcases h : ms.getD j none with _ | f
  · simp
  · simp only [Option.getD_some]
    exact hms j f h

/-- Every pair of the saturated shore is within the bounds. -/
theorem satShore_inv {g t n per : ℕ} {ms : List (Option Pat)} (hg : 0 < g)
    (hms : ∀ j f, ms.getD j none = some f → f.length ≤ n ∧ ∀ v, some v ∈ f → v < 2 ^ t) :
    ∀ a ∈ satShore g t n per ms, SatPairOK g (2 ^ t) n a :=
  saturate_inv hg (Nat.two_pow_pos t) (satPairOK_shoreGens hg hms)

/-- **The saturated pairs of a shore** are at most `g (n + 1) (2^t + 1)^n`. -/
theorem length_satShore_le {g t n per : ℕ} {ms : List (Option Pat)} (hg : 0 < g)
    (hms : ∀ j f, ms.getD j none = some f → f.length ≤ n ∧ ∀ v, some v ∈ f → v < 2 ^ t) :
    (satShore g t n per ms).length ≤ g * ((n + 1) * (2 ^ t + 1) ^ n) :=
  length_saturate_le hg (Nat.two_pow_pos t) (satPairOK_shoreGens hg hms)

/-- Normalized moments of a certificate have patterns of length at most `n` with values below
    `2^t`. -/
theorem hms_of_normMoments {w : PrimCert} (hmom : NormMoments w) (k : ℕ) :
    ∀ j f, (w.moments.getD k []).getD j none = some f → f.length ≤ w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t :=
  hmom k

/-- The saturated pairs of a shore of the cyclic datum of a certificate with normalized moments, with the bound
`h (q + 1) (h + 1)^q` at the period `h = 2^(t+1)` and `n ≤ q`. -/
theorem length_satShore_cyc_le {w : PrimCert} (hmom : NormMoments w) (k : ℕ) {q h : ℕ} (hn : w.n ≤ q)
    (hh : 2 ^ (w.t + 1) = h) :
    (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD k [])).length ≤
      h * ((q + 1) * (h + 1) ^ q) := by
  have hg := gradeMod_le w.couponExponent w.period w.t
  have ht : 2 ^ w.t ≤ h := by rw [← hh, pow_succ]; omega
  refine (length_satShore_le (gradeMod_pos _ _ _) (hms_of_normMoments hmom k)).trans ?_
  have e1 : (w.n + 1) * (2 ^ w.t + 1) ^ w.n ≤ (q + 1) * (h + 1) ^ q :=
    Nat.mul_le_mul (by omega) ((Nat.pow_le_pow_left (by omega) _).trans (Nat.pow_le_pow_right (by omega) hn))
  exact Nat.mul_le_mul (hg.trans ht) e1

/-! ### The generators of the cyclic palette -/

/-- The number of shore coupons is at most the number of pairs times `h`. -/
theorem length_shoreCoupons_le (s : Bool) (g h : ℕ) (L : List (ℕ × Pat)) :
    (shoreCoupons s g h L).length ≤ L.length * h := by
  induction L with
  | nil => simp [shoreCoupons]
  | cons p L ih =>
    simp only [shoreCoupons, List.flatMap_cons, List.length_append, List.length_map, List.length_cons] at ih ⊢
    have := List.length_filter_le (fun u => decide (u % g = p.1 % g)) (List.range h)
    rw [List.length_range] at this
    rw [Nat.succ_mul]
    omega

/-- With `S = 2 ^ (cc.1 + 1)` sorts, the cyclic palette has `2S + 1 + 2S² + 4` generators plus the
    shore coupons of the two sides. -/
theorem length_oddGens (cc : CycCode) : (oddGens cc).length = 2 * 2 ^ (cc.1 + 1) + 1 +
    2 * (2 ^ (cc.1 + 1) * 2 ^ (cc.1 + 1)) + (shoreCoupons false cc.2.1 (2 ^ (cc.1 + 1)) cc.2.2.2.2.1).length +
      (shoreCoupons true cc.2.1 (2 ^ (cc.1 + 1)) cc.2.2.2.2.2.1).length + 4 := by
  simp only [oddGens, List.length_append, List.length_flatMap, List.length_map, List.length_range,
    List.map_const', List.sum_replicate, smul_eq_mul, List.length_cons, List.length_nil, List.map_cons,
    List.map_nil, List.sum_cons, List.sum_nil]
  ring

/-- **The generator count of the cyclic palette**: `2h² + 2h + 5 + 2h · h (q + 1) (h + 1)^q`. -/
def oddGensN (q h : ℕ) : ℕ := 2 * h ^ 2 + 2 * h + 5 + 2 * h * (h * (q + 1) * (h + 1) ^ q)

/-- **The cyclic palette of a certificate with normalized moments has at most `oddGensN q h` generators**, for at most
`q` two-power labels at the period `h`. -/
theorem length_oddGens_le {c : SymPlGH.Decision.Run.SheetCode} {w : PrimCert} {cc : CycCode} {q h : ℕ}
    (hmom : NormMoments w) (hn : w.n ≤ q) (hcc : cycOf c w = some cc) (hh : 2 ^ (cc.1 + 1) = h) :
    (oddGens cc).length ≤ oddGensN q h := by
  have e : cc = cycData w.couponExponent w.period w.t w.n w.cExp w.moments := (Option.some.inj hcc).symm
  subst e
  have hh' : 2 ^ (w.t + 1) = h := hh
  rw [length_oddGens]
  have h0 := length_satShore_cyc_le hmom 0 hn hh'
  have h1 := length_satShore_cyc_le hmom 1 hn hh'
  have c0 := length_shoreCoupons_le false (gradeMod w.couponExponent w.period w.t) (2 ^ (w.t + 1))
    (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 0 []))
  have c1 := length_shoreCoupons_le true (gradeMod w.couponExponent w.period w.t) (2 ^ (w.t + 1))
    (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 1 []))
  change (2 * 2 ^ (w.t + 1) + 1 + 2 * (2 ^ (w.t + 1) * 2 ^ (w.t + 1)) +
    (shoreCoupons false (gradeMod w.couponExponent w.period w.t) (2 ^ (w.t + 1))
      (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 0 []))).length +
    (shoreCoupons true (gradeMod w.couponExponent w.period w.t) (2 ^ (w.t + 1))
      (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 1 []))).length + 4) ≤ _
  rw [hh'] at c0 c1 ⊢
  have m0 := Nat.mul_le_mul_right h h0
  have m1 := Nat.mul_le_mul_right h h1
  unfold oddGensN
  have e2 : h * ((q + 1) * (h + 1) ^ q) * h = h * (h * (q + 1) * (h + 1) ^ q) := by ring
  rw [e2] at m0 m1
  nlinarith

/-- **The leaf bound of a column table** (Section 44): the leaf rows and the identities of the sorts, each with at
most `(q!)^2` slot permutations. -/
def oddLeafN (x : ℕ × ℕ × ℕ × ℕ × ℕ × ℕ) : ℕ :=
  (1 + 2 * oddGensN x.1 x.2.1 + 2 * x.2.1) * (Nat.factorial (oddTableQ x.1 x.2.1)) ^ 2

/-! ### The size of the cyclic datum -/

/-- The size of a cyclic code is the sum of the sizes of its components. -/
theorem tyNorm_cycT (cc : CycCode) : tyNorm OddPal.Prog.cycT cc = cc.1 + (cc.2.1 + (cc.2.2.1 +
    (tyNorm (.list (.list .nat)) cc.2.2.2.1 + (tyNorm (.list pairTy) cc.2.2.2.2.1 +
      (tyNorm (.list pairTy) cc.2.2.2.2.2.1 + tyNorm (.option (.prod .bool .nat)) cc.2.2.2.2.2.2))))) := rfl

/-- The size of a list of bounded pairs is at most its length times `G + n (M + 1) + 1`. -/
theorem tyNorm_pairs_le {G M n : ℕ} {S : List (ℕ × Pat)} (hS : ∀ a ∈ S, SatPairOK G M n a) :
    tyNorm (.list pairTy) S ≤ S.length * (G + n * (M + 1) + 1) := by
  refine SymPlGH.Decision.Loops.tyNorm_list_le (a := pairTy) S (G + n * (M + 1)) fun a ha => ?_
  obtain ⟨h1, h2, h3⟩ := hS a ha
  have hp : tyNorm patTy a.2 ≤ a.2.length * (M + 1) := by
    refine (SymPlGH.Decision.Loops.tyNorm_list_le (a := .option .nat) a.2 M fun o ho => ?_).trans le_rfl
    rcases o with _ | v
    · exact Nat.zero_le _
    · exact Nat.succ_le_of_lt (h3 v ho)
  exact Nat.add_le_add h1.le (hp.trans (Nat.mul_le_mul_right (M + 1) h2))

/-- A member of a conditional list is a member of one of its two branches. -/
theorem mem_of_mem_cond {α : Type} {b : Bool} {X Y : List α} {c : α} (h : c ∈ (bif b then X else Y)) :
    c ∈ X ∨ c ∈ Y := by
  cases b
  · exact .inr h
  · exact .inl h

/-- The candidates of a shore carry indices of its pairs. -/
theorem shoreCands_lt (M : ℕ) (tr : Bool) (L : List (ℕ × Pat)) :
    ∀ c ∈ shoreCands M tr L, c.2.1 < L.length := by
  unfold shoreCands
  refine foldl_induction (fun acc : List (Bool × ℕ × Pat) => ∀ c ∈ acc, c.2.1 < L.length) _ (List.range L.length) []
    (fun c hc => by cases hc) (fun acc i hi hacc c hc => ?_)
  rcases mem_of_mem_cond hc with h | h
  · rcases List.mem_append.1 h with h | h
    · exact hacc c h
    · rw [List.mem_singleton.1 h]
      exact List.mem_range.1 hi
  · exact hacc c h

/-- The first good coupon is one of the listed coupons. -/
theorem firstGood_mem (M n : ℕ) (cExp : List (List ℕ)) (cs : List (Bool × ℕ × Pat)) :
    ∀ c, firstGood M n cExp cs = some c → c ∈ cs := by
  unfold firstGood
  refine foldl_induction (fun acc : Option (Bool × ℕ × Pat) => ∀ c, acc = some c → c ∈ cs) _ cs none
    (fun c hc => by cases hc) (fun acc c' hc' hacc c hc => ?_)
  rcases acc with _ | a
  · cases hb : (fullSupport n c'.2.2 || imageFull M n cExp c'.1 c'.2.2)
    · simp only [hb, Bool.cond_false, reduceCtorEq] at hc
    · simp only [hb, Bool.cond_true, Option.some.injEq] at hc
      rw [← hc]
      exact hc'
  · exact hacc c hc

/-- **The index of the unit field** is the index of a pair of one of the two shores. -/
theorem unitField_lt {g M n : ℕ} {cExp : List (List ℕ)} {left right : List (ℕ × Pat)} {b : Bool} {i : ℕ}
    (h : unitField g M n cExp left right = some (b, i)) : i < max left.length right.length := by
  have hc : ∀ c ∈ unitCandidates g left right, c.2.1 < max left.length right.length := by
    intro c hc
    rcases List.mem_append.1 hc with hc | hc
    · exact lt_max_of_lt_right (shoreCands_lt g false right c hc)
    · exact lt_max_of_lt_left (shoreCands_lt g true left c hc)
  unfold unitField at h
  rcases hf : firstGood M n cExp (unitCandidates g left right) with _ | c
  · rw [hf] at h
    rcases hu : unitCandidates g left right with _ | ⟨c, cs⟩
    · rw [hu] at h
      cases h
    · rw [hu] at h
      simp only [Option.some.injEq, Prod.mk.injEq] at h
      rw [← h.2]
      exact hc c (by rw [hu]; exact List.mem_cons_self)
  · rw [hf] at h
    simp only [Option.some.injEq, Prod.mk.injEq] at h
    rw [← h.2]
    exact hc c (firstGood_mem M n cExp _ c hf)

/-- The size of the unit field is at most the larger shore length. -/
theorem tyNorm_unitField_le {g M n : ℕ} (cExp : List (List ℕ)) (left right : List (ℕ × Pat)) :
    tyNorm (.option (.prod .bool .nat)) (unitField g M n cExp left right) ≤ max left.length right.length := by
  rcases h : unitField g M n cExp left right with _ | ⟨b, i⟩
  · exact Nat.zero_le _
  · show 0 + i + 1 ≤ _
    have := unitField_lt h
    omega

/-- The size of the normalized exponent table of a certificate is at most `n (n (2^t + 1) + 1)`. -/
theorem tyNorm_cExp_le {w : PrimCert} (hcx : NormCExp w) :
    tyNorm (.list (.list .nat)) w.cExp ≤ w.n * (w.n * (2 ^ w.t + 1) + 1) := by
  refine (SymPlGH.Decision.Loops.tyNorm_list_le (a := .list .nat) w.cExp (w.n * (2 ^ w.t + 1))
    fun l hl => ?_).trans (Nat.mul_le_mul_right _ hcx.1)
  obtain ⟨h1, h2⟩ := hcx.2 l hl
  exact (SymPlGH.Decision.Loops.tyNorm_list_le (a := .nat) l (2 ^ w.t) fun v hv => (h2 v hv).le).trans
    (Nat.mul_le_mul_right _ h1)

/-- **The size bound of the cyclic datum** at `q` two-power labels and the period `h`. -/
def oddCycN (q h : ℕ) : ℕ :=
  h + h + q + q * (q * (h + 1) + 1) + 2 * (h * ((q + 1) * (h + 1) ^ q) * (h + q * (h + 1) + 1)) +
    h * ((q + 1) * (h + 1) ^ q)

/-- **The cyclic datum of a normalized certificate has size at most `oddCycN q h`**, for at most `q` two-power labels
at the period `h`. -/
theorem tyNorm_cycOf_le {c : SymPlGH.Decision.Run.SheetCode} {w : PrimCert} {cc : CycCode} {q h : ℕ}
    (hmom : NormMoments w) (hcx : NormCExp w) (hn : w.n ≤ q) (hcc : cycOf c w = some cc)
    (hh : 2 ^ (cc.1 + 1) = h) : tyNorm OddPal.Prog.cycT cc ≤ oddCycN q h := by
  have e : cc = cycData w.couponExponent w.period w.t w.n w.cExp w.moments := (Option.some.inj hcc).symm
  subst e
  have hh' : 2 ^ (w.t + 1) = h := hh
  have ht : 2 ^ w.t ≤ h := by rw [← hh', pow_succ]; omega
  have htt : w.t ≤ h := (Nat.lt_two_pow_self).le.trans ht
  have hg := (gradeMod_le w.couponExponent w.period w.t).trans ht
  have hgp := gradeMod_pos w.couponExponent w.period w.t
  have l0 := length_satShore_cyc_le hmom 0 hn hh'
  have l1 := length_satShore_cyc_le hmom 1 hn hh'
  have n0 := tyNorm_pairs_le (satShore_inv hgp (hms_of_normMoments hmom 0) (per := w.period))
  have n1 := tyNorm_pairs_le (satShore_inv hgp (hms_of_normMoments hmom 1) (per := w.period))
  have hu := tyNorm_unitField_le (g := gradeMod w.couponExponent w.period w.t) (M := 2 ^ w.t) (n := w.n) w.cExp
    (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 0 []))
    (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 1 []))
  have hx := tyNorm_cExp_le hcx
  have hB : gradeMod w.couponExponent w.period w.t + w.n * (2 ^ w.t + 1) + 1 ≤ h + q * (h + 1) + 1 := by
    have : w.n * (2 ^ w.t + 1) ≤ q * (h + 1) := Nat.mul_le_mul hn (Nat.succ_le_succ ht)
    omega
  have m0 := Nat.mul_le_mul l0 hB
  have m1 := Nat.mul_le_mul l1 hB
  have hxq : w.n * (w.n * (2 ^ w.t + 1) + 1) ≤ q * (q * (h + 1) + 1) :=
    Nat.mul_le_mul hn (Nat.succ_le_succ (Nat.mul_le_mul hn (Nat.succ_le_succ ht)))
  have hum := max_le l0 l1
  have key : w.t + (gradeMod w.couponExponent w.period w.t + (w.n + (tyNorm (.list (.list .nat)) w.cExp +
      (tyNorm (.list pairTy)
        (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 0 [])) +
      (tyNorm (.list pairTy)
        (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 1 [])) +
      tyNorm (.option (.prod .bool .nat)) (unitField (gradeMod w.couponExponent w.period w.t) (2 ^ w.t) w.n w.cExp
        (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 0 []))
        (satShore (gradeMod w.couponExponent w.period w.t) w.t w.n w.period (w.moments.getD 1 [])))))))) ≤
      oddCycN q h := by
    unfold oddCycN
    omega
  rw [tyNorm_cycT]
  exact key

end SymPlGH.Decision.Compile.Bal.OddCol
