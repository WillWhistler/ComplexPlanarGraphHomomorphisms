module

public import SymPlGH.Decision.Branch.PrimFull
public import SymPlGH.Decision.Branch.PrimBounded

/-!
# The full check of Lemma 45.1 on the computed list of certificates

Lemma 45.1 with the bounds of Theorem 45.2. At a sorted sheet with finite raw type the
certificate of the choices of `sorted_witness`, carrying the tables of its outcome
(`cxT`, `moT`, `blT`), is a candidate (`primWitT_mem`) and passes the check, with its dyadic
test (`primWitT_twoPow`), and the tests of its description (`primaryCert_of_buildFacts`,
`certMatchB_of_tables`); its normalized moments are lists of `n` exponents below `2^t` (`zexp_lt`), its
two-power table has `n` rows of `n` exponents below `2^t`, and its choices have the laws `WitLaws`
(`exists_fullWitness`; `mem_of_getD_eq_some` reads an entry of a list). Hence
`PrimaryCompleteB primaryCertFull primCands` (`primaryCertFull_completeB`).
-/

@[expose] public section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Assembly SymPlGH.Decision.Bounded

/-- The exponent `zexp t z` is below `2^t`. -/
theorem zexp_lt (t : ℕ) (z : ℂ) : zexp t z < 2 ^ t := by
  unfold zexp
  split
  · exact (Classical.choose_spec ‹∃ e, e < 2 ^ t ∧ zetaTwo t ^ e = z›).1
  · positivity

/-- The two-power part of the bounded period is at most the period. -/
theorem two_pow_nuN_le (c : SheetCode) : 2 ^ nuN c ≤ Spec.tExp c := by
  rw [← two_pow_mul_oddN c]; exact Nat.le_mul_of_pos_right _ (oddN_pos c)

/-- A list whose entry at `j` is `some a` contains `some a`. -/
theorem mem_of_getD_eq_some {α : Type*} {l : List (Option α)} {j : ℕ} {a : α} (h : l.getD j none = some a) :
    some a ∈ l := by
  rw [List.getD_eq_getElem?_getD] at h
  cases hj : l[j]? with
  | none => rw [hj] at h; exact absurd h (by simp)
  | some o =>
    rw [hj, Option.getD_some] at h
    subst h
    exact List.mem_iff_getElem?.mpr ⟨j, hj⟩

/-- **The certificate of the choices at a sorted sheet with finite raw type**: a candidate
passing the full check of Lemma 45.1, of index `t = ν₂(N)` (`nuN c`), whose normalized moments are
lists of `n` exponents below `2^t`, whose two-power table has `n` rows of `n` exponents below `2^t`, and
whose choices have the laws `WitLaws`. -/
theorem exists_fullWitness {c : SheetCode} {l r : ℕ} {F : PlanarCounting.Statement.ExactFieldPresentation}
    {B : Fin l → Fin r → F.K} (hd : Denotes c (.sorted F B)) (hS : (EdgeProblem.sorted F B).IsSheet)
    (hFRT : (EdgeProblem.sorted F B).FRT) (hs : isSortedB c = true) :
    ∃ w ∈ primCands c, primaryCertFull c w = true ∧
      (w.t = nuN c ∧ (∀ k j f, (w.moments.getD k []).getD j none = some f →
          f.length ≤ w.n ∧ ∀ v, some v ∈ f → v < 2 ^ w.t) ∧
        (w.cExp.length ≤ w.n ∧ ∀ l ∈ w.cExp, l.length ≤ w.n ∧ ∀ v ∈ l, v < 2 ^ w.t)) ∧
      ∀ h : ShapeOK w l r, WitLaws B (toIn h) := by
  have hc := ordinary_false_of_isSortedB hs
  obtain ⟨L, hL, E⟩ := entryVals_of_denotes hd hS
  obtain ⟨q, m, n, lcl, rcl, lrep, rrep, row, col, I, hf, hsh, hto, hql, hm, hn, hqmn, hIq, hIn, hIt, hIp,
    hlaws⟩ := sorted_witness hL E hS hFRT
  have h := hsh (cxT B I) (moT B I) (blT B I)
  have hti := hto (cxT B I) (moT B I) (blT B I) h
  -- bounds
  have hb : l + Spec.tExp c ≤ primBound c := by
    unfold primBound; rw [E.rows]; omega
  have hnq : n ≤ q := by rw [hqmn]; exact Nat.le_mul_of_pos_left _ hm
  have h2 : 2 ^ I.t ≤ primBound c := by rw [hIt]; have := two_pow_nuN_le c; omega
  have hz : ∀ z : ℂ, zexp I.t z ≤ primBound c := fun z => by have := zexp_lt I.t z; omega
  have hNb : I.period ≤ primBound c := by rw [hIp]; omega
  have hnb : I.n ≤ primBound c := by rw [hIn]; omega
  have hqb : I.q ≤ primBound c := by rw [hIq]; omega
  have h6 : 2 ≤ primBound c := by unfold primBound; omega
  refine ⟨primWitT c lcl rcl lrep rrep row col (cxT B I) (moT B I) (blT B I),
    primWitT_mem E.rows E.cols hql hm hn hqmn ?_ ?_ ?_, ?_, ⟨rfl, ?_, ?_⟩,
    fun h' => by rw [hto _ _ _ h']; exact hlaws⟩
  · refine ⟨by simpa [cxT] using hnb, fun u hu => ?_⟩
    obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hu
    refine ⟨by simpa using hnb, fun y hy => ?_⟩
    obtain ⟨v, rfl⟩ := List.mem_ofFn.1 hy
    exact hz _
  · refine ⟨by simpa [moT] using h6, fun u hu => ?_⟩
    simp only [moT, List.mem_cons, List.not_mem_nil, or_false] at hu
    have key : ∀ side, ∀ o ∈ List.ofFn fun j : Fin I.period => momTab B I side j,
        ∀ f, o = some f → f.length ≤ primBound c ∧ ∀ o' ∈ f, ∀ e, o' = some e → e ≤ primBound c := by
      intro side o ho f hof
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
      unfold momTab at hof
      split at hof
      · exact absurd hof (by simp)
      · cases hof
        refine ⟨by simpa using hnb, fun o' ho' e he => ?_⟩
        obtain ⟨x, rfl⟩ := List.mem_ofFn.1 ho'
        unfold colTab at he
        split at he
        · exact absurd he (by simp)
        · cases he; exact hz _
    rcases hu with rfl | rfl
    · exact ⟨by simpa using hNb, key false⟩
    · exact ⟨by simpa using hNb, key true⟩
  · refine ⟨by simpa [blT] using h6, fun u hu => ?_⟩
    simp only [blT, List.mem_cons, List.not_mem_nil, or_false] at hu
    have key : ∀ side, ∀ o ∈ List.ofFn fun j : Fin I.period => bTab B I side j,
        ∀ i, o = some i → i ≤ primBound c := by
      intro side o ho i hoi
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
      unfold bTab at hoi
      split at hoi
      · exact absurd hoi (by simp)
      · cases hoi; have := (baseCls B I side j ‹_›).isLt; omega
    rcases hu with rfl | rfl
    · exact ⟨by simpa using hNb, key false⟩
    · exact ⟨by simpa using hNb, key true⟩
  · have hf' : BuildFacts B (toIn h) := by rw [hti]; exact hf
    simp only [primaryCertFull, Bool.and_eq_true]
    refine ⟨primaryCert_of_buildFacts hL E hc h
        (primWitT_twoPow hL lcl rcl lrep rrep row col (cxT B I) (moT B I) (blT B I)) hf',
      certMatchB_of_tables hL E h hf' ?_ ?_ ?_⟩
    · rw [hti]; rfl
    · rw [hti]; rfl
    · rw [hti]; rfl
  · -- the normalized moments: `n` exponents below `2^t`
    have key : ∀ side, ∀ o ∈ List.ofFn fun j : Fin I.period => momTab B I side j,
        ∀ f, o = some f → f.length ≤ n ∧ ∀ o' ∈ f, ∀ v, o' = some v → v < 2 ^ nuN c := by
      intro side o ho f hof
      obtain ⟨j, rfl⟩ := List.mem_ofFn.1 ho
      unfold momTab at hof
      split at hof
      · exact absurd hof (by simp)
      · cases hof
        refine ⟨by simp [hIn], fun o' ho' v hv => ?_⟩
        obtain ⟨x, rfl⟩ := List.mem_ofFn.1 ho'
        unfold colTab at hv
        split at hv
        · exact absurd hv (by simp)
        · cases hv
          rw [← hIt]
          exact zexp_lt _ _
    intro k j f hf
    change ((moT B I).getD k []).getD j none = some f at hf
    change f.length ≤ n ∧ ∀ v, some v ∈ f → v < 2 ^ nuN c
    have kf : ∀ side, (∀ o ∈ List.ofFn fun j : Fin I.period => momTab B I side j,
        ∀ f, o = some f → f.length ≤ n ∧ ∀ o' ∈ f, ∀ v, o' = some v → v < 2 ^ nuN c) →
        some f ∈ List.ofFn (fun j : Fin I.period => momTab B I side j) →
        f.length ≤ n ∧ ∀ v, some v ∈ f → v < 2 ^ nuN c := fun side hk hm =>
      ⟨(hk _ hm f rfl).1, fun v hv => (hk _ hm f rfl).2 _ hv v rfl⟩
    rcases k with _ | _ | k
    · exact kf false (key false) (mem_of_getD_eq_some hf)
    · exact kf true (key true) (mem_of_getD_eq_some hf)
    · exact absurd hf (by simp [moT])
  · -- the two-power table: `n` rows of `n` exponents below `2^t`
    change (cxT B I).length ≤ n ∧ ∀ u ∈ cxT B I, u.length ≤ n ∧ ∀ v ∈ u, v < 2 ^ nuN c
    refine ⟨by simp [cxT, hIn], fun u hu => ?_⟩
    obtain ⟨x, rfl⟩ := List.mem_ofFn.1 hu
    refine ⟨by simp [hIn], fun v hv => ?_⟩
    obtain ⟨y, rfl⟩ := List.mem_ofFn.1 hv
    rw [← hIt]
    exact zexp_lt _ _

/-- **Completeness of the full check of Lemma 45.1 on the computed list.** -/
theorem primaryCertFull_completeB : PrimaryCompleteB primaryCertFull primCands := by
  intro c S hd hS hFRT hs
  cases S with
  | ordinary P => exact absurd hd.1 (by simp [ordinary_false_of_isSortedB hs, EdgeProblem.isOrdinary])
  | sorted F B =>
    obtain ⟨w, hw, hp, -⟩ := exists_fullWitness hd hS hFRT hs
    exact ⟨w, hw, hp⟩

end SymPlGH.Decision.Branch
