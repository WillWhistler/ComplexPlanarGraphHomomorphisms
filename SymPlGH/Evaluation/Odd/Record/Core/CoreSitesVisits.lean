module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreReadRoute
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSegLabels
public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportSegment

/-!
# Every site of the tokens of a node is the root token of a reached visit

Lemma 14.36 (the readings of the nested fold are read at the visits of the
walk of a core), with the sites of the tokens of Lemma 14.37.

The sites of the tokens of the node of a visit (`tokenSitesOf`) are the lifts and the twists at which the walk reads
the arms of its composites and tensor products. Conversely to `walkVisits_sites`, every site is the site of the root
token of a visit reached from the visit (`walkVisits_of_site`): the walk steps into the arm containing the token. The
visits reached from a reached visit are reached (`WalkVisits.trans`). So every visit of the walk of a core listed by
`coreVisitSites` is the root token of a visit of the walk of the core reached from its second arm
(`coreVisitSites_reached`). A read descriptor of a core is its input letter, the codes of its closure, or a reading at
a visit of its walk (`mem_coreReadDescs_cases`); and at the position of its tokens among descriptors followed by others
lies the descriptor, when the tokens of the first descriptors are distinct (`descPos_append_spec`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Record.Direct (CExpr)
open EvenProg (rootAt tokens_length_comp tokens_length_tensor tokens_length_pos)

section Sites

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {inProgram outP : CExpr S → H}
  {carries : Fin S.coupons → Bool} {island : CExpr S → Bool} {V : Type} {node : V → CExpr S}
  {lift twist : V → H} {tok : V → ℕ} {armCL armCR armTL armTR : V → CExpr S → CExpr S → V}

omit [Group H] in
/-- **The visits reached from a reached visit are reached.** -/
theorem WalkVisits.trans {a b c : V} (h₁ : WalkVisits carries island node armCL armCR armTL armTR a b)
    (h₂ : WalkVisits carries island node armCL armCR armTL armTR b c) :
    WalkVisits carries island node armCL armCR armTL armTR a c := by
  induction h₂ with
  | root => exact h₁
  | compL _ hn hi ih => exact WalkVisits.compL ih hn hi
  | compR _ hn hi ih => exact WalkVisits.compR ih hn hi
  | tensorL _ hn ih => exact WalkVisits.tensorL ih hn
  | tensorR _ hn ih => exact WalkVisits.tensorR ih hn

omit [Group H] in
/-- The site of a token of a list of no sites followed by one site is that site, at the last token. -/
theorem getElem?_replicate_append_some {k i : ℕ} {x st : H × H}
    (h : (List.replicate k (none : Option (H × H)) ++ [some x])[i]? = some (some st)) : i = k ∧ x = st := by
  by_cases hi : i < k
  · rw [List.getElem?_append_left (by simpa using hi), List.getElem?_replicate] at h
    simp [hi] at h
  · rw [List.getElem?_append_right (by simpa using hi)] at h
    rcases Nat.lt_or_ge (i - k) 1 with h1 | h1
    · have hik : i = k := by simp at hi; omega
      subst hik
      simp at h
      exact ⟨rfl, h⟩
    · rw [List.getElem?_eq_none (by simpa using h1)] at h
      cases h

/-- The site of a leaf is the site of the visit at its root token. -/
theorem walkVisits_of_site_leaf {c : CExpr S} (hc : IsLeafC c) (v₀ : V) (hn : node v₀ = c) (i : ℕ) (st : H × H)
    (h : (tokenSitesOf inProgram outP carries island c (lift v₀) (twist v₀))[i]? = some (some st)) :
    ∃ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v ∧ rootAt (tok v) (node v) = tok v₀ + i ∧
      lift v = st.1 ∧ twist v = st.2 := by
  rw [tokenSitesOf_of_isLeafC inProgram outP carries island hc] at h
  obtain ⟨rfl, rfl⟩ := getElem?_replicate_append_some h
  refine ⟨v₀, WalkVisits.root, ?_, rfl, rfl⟩
  rw [hn]
  unfold rootAt
  have := tokens_length_pos c
  omega

/-- **Every site of the tokens of a node is the site of the root token of a reached visit** (Lemma 14.37): when the
arms move the lift, the twist and the first token as the sites (`SiteArms`), at a site of the token `i` of the node of
a visit `v₀` there is a visit reached from `v₀` whose root token is `tok v₀ + i` and whose lift and twist are the
site. -/
theorem walkVisits_of_site (ha : SiteArms inProgram outP node lift twist tok armCL armCR armTL armTR) :
    ∀ (c : CExpr S) (v₀ : V), node v₀ = c → ∀ (i : ℕ) (st : H × H),
      (tokenSitesOf inProgram outP carries island c (lift v₀) (twist v₀))[i]? = some (some st) →
      ∃ v, WalkVisits carries island node armCL armCR armTL armTR v₀ v ∧ rootAt (tok v) (node v) = tok v₀ + i ∧
        lift v = st.1 ∧ twist v = st.2
  | .comp f g, v₀, hn, i, st, h => by
      rw [tokenSitesOf.eq_1] at h
      split_ifs at h with hi
      · obtain ⟨rfl, rfl⟩ := getElem?_replicate_append_some h
        refine ⟨v₀, WalkVisits.root, ?_, rfl, rfl⟩
        rw [hn]
        unfold rootAt
        rw [tokens_length_comp]
        omega
      · have hi' : (island (.comp f g) || occReadNode carries f g) = false := by simpa using hi
        have lf := length_tokenSitesOf inProgram outP carries island f (lift v₀) (twist v₀)
        have lg := length_tokenSitesOf inProgram outP carries island g (lift v₀) 1
        obtain ⟨n1, l1, t1, k1⟩ := ha.cl v₀ f g
        obtain ⟨n2, l2, t2, k2⟩ := ha.cr v₀ f g
        by_cases h₁ : i < f.tokens.length
        · rw [List.append_assoc, List.getElem?_append_left (by rw [lf]; exact h₁)] at h
          rw [← l1, ← t1] at h
          obtain ⟨v, hv, hr, hl, ht⟩ := walkVisits_of_site ha f (armCL v₀ f g) n1 i st h
          exact ⟨v, WalkVisits.trans (WalkVisits.compL WalkVisits.root hn hi') hv, by rw [hr, k1], hl, ht⟩
        · by_cases h₂ : i < f.tokens.length + g.tokens.length
          · rw [List.append_assoc, List.getElem?_append_right (by rw [lf]; omega), lf,
              List.getElem?_append_left (by rw [lg]; omega)] at h
            rw [← l2, ← t2] at h
            obtain ⟨v, hv, hr, hl, ht⟩ := walkVisits_of_site ha g (armCR v₀ f g) n2 (i - f.tokens.length) st h
            refine ⟨v, WalkVisits.trans (WalkVisits.compR WalkVisits.root hn hi') hv, ?_, hl, ht⟩
            rw [hr, k2]
            omega
          · rw [List.getElem?_append_right (by rw [List.length_append, lf, lg]; omega), List.length_append, lf,
              lg] at h
            rcases Nat.lt_or_ge (i - (f.tokens.length + g.tokens.length)) 1 with h3 | h3
            · have hi3 : i = f.tokens.length + g.tokens.length := by omega
              subst hi3
              simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
              subst h
              refine ⟨v₀, WalkVisits.root, ?_, rfl, rfl⟩
              rw [hn]
              unfold rootAt
              rw [tokens_length_comp]
              omega
            · rw [List.getElem?_eq_none (by simpa using h3)] at h
              cases h
  | .tensor f g, v₀, hn, i, st, h => by
      rw [tokenSitesOf.eq_2] at h
      have lf := length_tokenSitesOf inProgram outP carries island f (permLift (outP g) (lift v₀))
        (permTwist (inProgram g) (outP g) (lift v₀) * twist v₀)
      have lg := length_tokenSitesOf inProgram outP carries island g (lift v₀) (twist v₀)
      obtain ⟨n1, l1, t1, k1⟩ := ha.tl v₀ f g
      obtain ⟨n2, l2, t2, k2⟩ := ha.tr v₀ f g
      by_cases h₁ : i < f.tokens.length
      · rw [List.append_assoc, List.getElem?_append_left (by rw [lf]; exact h₁)] at h
        rw [← l1, ← t1] at h
        obtain ⟨v, hv, hr, hl, ht⟩ := walkVisits_of_site ha f (armTL v₀ f g) n1 i st h
        exact ⟨v, WalkVisits.trans (WalkVisits.tensorL WalkVisits.root hn) hv, by rw [hr, k1], hl, ht⟩
      · by_cases h₂ : i < f.tokens.length + g.tokens.length
        · rw [List.append_assoc, List.getElem?_append_right (by rw [lf]; omega), lf,
            List.getElem?_append_left (by rw [lg]; omega)] at h
          rw [← l2, ← t2] at h
          obtain ⟨v, hv, hr, hl, ht⟩ := walkVisits_of_site ha g (armTR v₀ f g) n2 (i - f.tokens.length) st h
          refine ⟨v, WalkVisits.trans (WalkVisits.tensorR WalkVisits.root hn) hv, ?_, hl, ht⟩
          rw [hr, k2]
          omega
        · rw [List.getElem?_append_right (by rw [List.length_append, lf, lg]; omega), List.length_append, lf,
            lg] at h
          rcases Nat.lt_or_ge (i - (f.tokens.length + g.tokens.length)) 1 with h3 | h3
          · have hi3 : i = f.tokens.length + g.tokens.length := by omega
            subst hi3
            simp only [Nat.sub_self, List.getElem?_cons_zero, Option.some.injEq] at h
            subst h
            refine ⟨v₀, WalkVisits.root, ?_, rfl, rfl⟩
            rw [hn]
            unfold rootAt
            rw [tokens_length_tensor]
            omega
          · rw [List.getElem?_eq_none (by simpa using h3)] at h
            cases h
  | .occ k, v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .occ k) trivial v₀ hn i st h
  | .read a, v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .read a) trivial v₀ hn i st h
  | .table l p p', v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .table l p p') trivial v₀ hn i st h
  | .identity w, v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .identity w) trivial v₀ hn i st h
  | .cup w, v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .cup w) trivial v₀ hn i st h
  | .cap w, v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .cap w) trivial v₀ hn i st h
  | .select ls, v₀, hn, i, st, h => walkVisits_of_site_leaf (c := .select ls) trivial v₀ hn i st h

end Sites

/-! ## The read descriptors -/

section Descs

/-- **At the position of its tokens lies the descriptor** among descriptors followed by others, when the tokens of the
first descriptors are distinct (`descPos_spec`): the first position with its tokens is among the first descriptors. -/
theorem descPos_append_spec {Ξ : Type} {l₁ l₂ : List (ℕ × ℕ × Ξ)} (hnd : (l₁.map fun d => (d.1, d.2.1)).Nodup)
    {d : ℕ × ℕ × Ξ} (hd : d ∈ l₁) : (l₁ ++ l₂)[descPos (l₁ ++ l₂) d.1 d.2.1]? = some d := by
  obtain ⟨h, he⟩ := descPos_spec hnd hd
  have e : descPos (l₁ ++ l₂) d.1 d.2.1 = descPos l₁ d.1 d.2.1 := by
    unfold descPos at h ⊢
    rw [List.findIdx_append]
    exact ite_eq_left h
  rw [e, List.getElem?_append_left h, List.getElem?_eq_getElem h, he]

variable {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] (inProgram outP : CExpr S → H)
  (carries : Fin S.coupons → Bool) (islC : CExpr S → Bool) {Ξ : Type} (kindAt : ℕ → ℕ) (shapeAt : ℕ → H → Ξ)
  (ξIn : Ξ)

/-- **The read descriptors of a core** `(p, U, a, ρ)` are its input letter at its root token, the codes of its closure
at the token before `a`, and the readings at the visits of its walk with the kind code `0` or `1`. -/
theorem mem_coreReadDescs_cases (y : ℕ × CExpr S × ℕ × H) {d : ℕ × ℕ × Ξ}
    (hd : d ∈ coreReadDescs inProgram outP carries islC kindAt shapeAt ξIn y) :
    d = (y.1, y.1, ξIn) ∨ d = (y.1, y.2.2.1 - 1, shapeAt (y.2.2.1 - 1) y.2.2.2) ∨
      ∃ ts ∈ coreVisitSites inProgram outP carries islC y.2.1 y.2.2.1 y.2.2.2, (kindAt ts.1 = 0 ∨ kindAt ts.1 = 1) ∧
        d = (y.1, ts.1, shapeAt ts.1 ts.2.1) := by
  simp only [coreReadDescs, List.mem_cons] at hd
  rcases hd with rfl | rfl | hd
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · obtain ⟨ts, hts, he⟩ := List.mem_filterMap.mp hd
    split_ifs at he with hk
    · cases he
      refine Or.inr (Or.inr ⟨ts, hts, ?_, rfl⟩)
      simpa using hk

/-- A visit of the walk of a core listed by `coreVisitSites` is a site of the tokens of its enlarged root. -/
theorem mem_coreVisitSites_iff {U : CExpr S} {a : ℕ} {ρ : H} {ts : ℕ × H × H} :
    ts ∈ coreVisitSites inProgram outP carries islC U a ρ ↔
      ∃ i, ts.1 = a + i ∧ (tokenSitesOf inProgram outP carries islC U ρ 1)[i]? = some (some ts.2) := by
  unfold coreVisitSites
  rw [List.mem_filterMap]
  constructor
  · rintro ⟨i, hi, he⟩
    rw [List.mem_range] at hi
    obtain ⟨st, hst, rfl⟩ := Option.map_eq_some_iff.mp he
    refine ⟨i, rfl, ?_⟩
    rw [List.getD_eq_getElem?_getD] at hst
    rw [List.getElem?_eq_getElem (by rw [length_tokenSitesOf]; exact hi)] at hst ⊢
    simpa using hst
  · rintro ⟨i, h1, h2⟩
    have hi : i < U.tokens.length := by
      rw [← length_tokenSitesOf inProgram outP carries islC U ρ 1]
      exact (List.getElem?_eq_some_iff.mp h2).1
    refine ⟨i, List.mem_range.mpr hi, ?_⟩
    rw [List.getD_eq_getElem?_getD, h2]
    simp only [Option.getD_some, Option.map_some]
    rw [← h1]

end Descs

/-! ## The visits listed by the sites -/

section Reached

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  {Wk : CoreWalk R S H d mv (Fin N → Fin q)} {Ev : CoreEval Wk M hsize Λ val} {leafL : ℕ → Bool} {nC : ℕ}
  {carries : Fin S.coupons → Bool}

/-- **Every visit of the walk of a core listed by its sites is the root token of a reached visit** (Lemma 14.37): from a
start with the twist `1`, its node, its lift and its first token. -/
theorem coreVisitSites_reached {p₀ : CoreVisit.Of Wk × ℕ × ℕ} (h1 : p₀.1.s = 1) {ts : ℕ × H × H}
    (hts : ts ∈ coreVisitSites Wk.inProgram Wk.outP carries (isLeafC leafL) p₀.1.row.node p₀.2.1 p₀.1.row.ρ) :
    ∃ p, CoreReachedAt Wk Ev leafL nC carries p₀ p ∧ rootAt p.2.1 p.1.row.node = ts.1 ∧ p.1.row.ρ = ts.2.1 ∧
      p.1.s = ts.2.2 := by
  obtain ⟨i, hi, hs⟩ := (mem_coreVisitSites_iff Wk.inProgram Wk.outP carries (isLeafC leafL)).mp hts
  have ha : SiteArms Wk.inProgram Wk.outP (fun p : CoreVisit.Of Wk × ℕ × ℕ => p.1.row.node) (fun p => p.1.row.ρ)
      (fun p => p.1.s) (fun p => p.2.1) (CoreVisit.atCL Wk) (CoreVisit.atCR Wk Ev leafL nC carries)
      (CoreVisit.atTL Wk) (CoreVisit.atTR Wk Ev leafL nC carries) :=
    ⟨fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩, fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩,
      fun _ _ _ => ⟨rfl, rfl, rfl, rfl⟩⟩
  rw [← h1] at hs
  obtain ⟨p, hp, hr, hl, ht⟩ := walkVisits_of_site ha p₀.1.row.node p₀ rfl i ts.2 hs
  exact ⟨p, hp, by rw [hr, hi], hl, ht⟩

end Reached

end SymPlGH.Evaluation.Odd.Record
