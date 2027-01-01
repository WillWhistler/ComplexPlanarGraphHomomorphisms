module

public import SymPlGH.Hardness.Sorted.CyclesPhase

/-!
# (Corollary 27.11): the phases on arbitrary drawings

Corollary 27.11 (i). For a constraint function `A` of arity
`n`, the one-constraint network `oneNet n` has all `n` links going to
the same variable Lemma 27.9; with its factorization `F₁`, the
coefficient `φ_g(T) = L_g[T]` of a set `T` of legs defines the one-bit
signatures of `A` (`phi`). For every network with a factorization and
every even set `S`,

  `L_g[S] = ∏_c φ_{c,g}(S|_c)`        (Corollary 27.11, `Net.Factorization.coeff_eq_prod`)

where `S|_c` is the set of legs of `c` in `S`. The proof follows the
text: both sides are one at the empty set, and around every simple cycle
they change by the same ratio, read in the network and in the
one-constraint networks of the constraints of the cycle through the
relation (`Net.Factorization.cycle_relation`), applied to the
two-link cycle through the two legs of the cycle at that constraint.
-/

@[expose] public section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

noncomputable section

namespace SymPlGH.Hardness.Sorted.Cycles

open PlanarHom.Boolean (Cube)
open MvPolynomial
open scoped Classical symmDiff

variable {e : ℕ} {G : Type}

/-- **The one-constraint network** of Lemma 27.9: one constraint with `n`
legs, each linked to the same variable. -/
def oneNet (n : ℕ) : Net (Fin n) Unit Unit where
  ar _ := n
  leg _ := id
  leg_inj _ := Function.injective_id
  src _ := .inl ()
  tgt _ := ()
  src_leg _ _ := rfl
  leg_of_src a _ _ := ⟨a, rfl⟩

/-- The one-bit signature `φ_g(T) = L_g[T]` read in the one-constraint
network. -/
def phi {group : Fin e → G} {n : ℕ} {A : (Fin n → Cube e) → ℂ}
    (F₁ : (oneNet n).Factorization group (fun _ => A)) (g : Net.Grp group) (T : Finset (Fin n)) :
    ℂ :=
  (F₁.L g).coeff (eS g.1 T)

/-- In the one-constraint network, every link has one end at the variable. -/
theorem oneNet_endCount {n : ℕ} (k : Fin n) : (oneNet n).endCount () k = 1 := by
  simp [Net.endCount, oneNet]

/-- In the one-constraint network, a set of links is even exactly when it has even size. -/
theorem oneNet_evenSet_iff {n : ℕ} (T : Finset (Fin n)) :
    (oneNet n).EvenSet T ↔ Even T.card := by
  have hsum : ∀ v : Unit, ∑ a ∈ T, (oneNet n).endCount v a = T.card := fun v => by
    cases v
    rw [Finset.sum_congr rfl fun k _ => oneNet_endCount k, Finset.sum_const, smul_eq_mul, mul_one]
  unfold Net.EvenSet
  constructor
  · rintro ⟨_, h⟩; rw [← hsum ()]; exact h ()
  · intro h
    refine ⟨fun c => ?_, fun v => by rw [hsum v]; exact h⟩
    rw [(oneNet n).card_legs_eq T c]
    have : ∀ a, (oneNet n).ends a (.inl c) = 1 := fun a => by simp [Net.ends, oneNet]
    simp only [this, Finset.sum_const, smul_eq_mul, mul_one]
    exact h

/-- The weight of an admissible labelling of the one-constraint network is the constraint value. -/
theorem oneNet_wt {n : ℕ} (A : (Fin n → Cube e) → ℂ) {η : Fin n → Cube e}
    (h : (oneNet n).VarOK η) : (oneNet n).wt (fun _ => A) η = A η := by
  simp only [Net.wt, h, ↓reduceIte, Fintype.prod_unique]
  rfl

/-- The two-link cycle through the legs `p ≠ q` of the one-constraint
network. -/
def oneCycle {n : ℕ} {p q : Fin n} (hpq : p ≠ q) : (oneNet n).Cycle where
  k := 2
  pos := two_pos
  vtx t := if t.val = 0 then .inl () else .inr ()
  lnk t := if t.val = 0 then p else q
  vtx_inj s t h := by
    fin_cases s <;> fin_cases t <;> simp_all
  lnk_inj s t h := by
    fin_cases s <;> fin_cases t <;> simp_all [Ne.symm hpq]
  joins t := by
    have ht := t.2
    by_cases h1 : t.val = 0
    · have : (Net.nxt t).val = 1 := by simp [Net.nxt, h1]
      simp [h1, this, Net.Joins, oneNet]
    · have : (Net.nxt t).val = 0 := by
        simp only [Net.nxt]; rw [show t.val = 1 by omega]
      simp [h1, this, Net.Joins, oneNet]

/-- The links of the two-leg cycle are the two legs. -/
theorem oneCycle_links {n : ℕ} {p q : Fin n} (hpq : p ≠ q) : (oneCycle hpq).links = {p, q} := by
  ext k
  simp only [Net.Cycle.links, oneCycle, Finset.mem_image, Finset.mem_univ, true_and,
    Finset.mem_insert, Finset.mem_singleton]
  constructor
  · rintro ⟨t, ht⟩
    fin_cases t <;> simp_all [eq_comm]
  · rintro (rfl | rfl)
    · exact ⟨⟨0, two_pos⟩, Finset.mem_univ _, by simp⟩
    · exact ⟨⟨1, one_lt_two⟩, Finset.mem_univ _, by simp⟩

variable {Lk Cn V : Type} [Fintype Lk] [Fintype Cn] [Fintype V]

namespace Net

variable {N : Net Lk Cn V}

/-- The legs of `c` in `S`. -/
def restr (N : Net Lk Cn V) (c : Cn) (S : Finset Lk) : Finset (Fin (N.ar c)) :=
  Finset.univ.filter fun k => N.leg c k ∈ S

/-- Restricting a full-group labelling to a constraint is composing with its legs. -/
theorem etaS_restr (group : Fin e → G) (g : G) (c : Cn) (S : Finset Lk) :
    etaS group g (N.restr c S) = etaS group g S ∘ N.leg c := by
  funext k
  simp [etaS, restr]

/-- **(Corollary 27.11).** -/
theorem Factorization.coeff_eq_prod {group : Fin e → G}
    {A : (c : Cn) → (Fin (N.ar c) → Cube e) → ℂ} (hA : ∀ c, NormalFn group (N.ar c) (A c))
    (F : N.Factorization group A) (F₁ : ∀ c, (oneNet (N.ar c)).Factorization group (fun _ => A c))
    (g : Grp group) :
    ∀ S : Finset Lk, N.EvenSet S →
      (F.L g).coeff (eS g.1 S) = ∏ c, phi (F₁ c) g (N.restr c S) := by
  obtain ⟨i₀, hi₀⟩ := g.2
  intro S
  induction S using Finset.strongInduction with
  | H S ih =>
  intro hS
  by_cases hne : S.Nonempty
  swap
  · rw [Finset.not_nonempty_iff_eq_empty.mp hne]
    have h0 : eS g.1 (∅ : Finset Lk) = 0 := by simp [eS]
    rw [h0, ← constantCoeff_eq, F.one]
    refine (Finset.prod_eq_one fun c _ => ?_).symm
    have : N.restr c ∅ = ∅ := by simp [restr]
    rw [phi, this, show eS g.1 (∅ : Finset (Fin (N.ar c))) = 0 by simp [eS], ← constantCoeff_eq,
      (F₁ c).one]
  obtain ⟨Z, hZS⟩ := N.exists_cycle hS hne
  set C := Z.links
  set S' := S \ C
  have hS' : N.EvenSet S' := N.evenSet_sdiff hS Z.even_set hZS
  have hlt : S' ⊂ S := by
    refine Finset.sdiff_ssubset hZS ⟨_, Z.lnk_mem ⟨0, Z.pos⟩⟩
  have hSS : S' ∆ C = S := by
    ext a
    simp only [S', Finset.mem_symmDiff, Finset.mem_sdiff]
    have := @hZS a
    tauto
  have hih := ih S' hlt hS'
  have hrel := F.cycle_relation hA g hS' Z hi₀
  rw [hSS, hih] at hrel
  -- the same relation constraint by constraint
  have hS'0 : N.wt A (etaS group g.1 S') ≠ 0 := (N.wt_etaS_ne_zero_iff group hA g.2 S').mpr hS'
  have hvS := varOK_of_wt_ne_zero hS'0
  have hvF := N.varOK_etaFlip group g.2 hS' Z i₀
  have hloc : ∀ c, A c (etaS group g.1 S' ∘ N.leg c) * phi (F₁ c) g (N.restr c S) =
      phi (F₁ c) g (N.restr c S') * A c (etaFlip group g.1 S' C i₀ ∘ N.leg c) := by
    intro c
    by_cases hc : ∃ t, Z.vtx t = .inl c
    · obtain ⟨t, ht⟩ := hc
      obtain ⟨s, rfl⟩ := Z.exists_pred t
      obtain ⟨p, q, hpq, hp, hq, hr⟩ := Z.legs_at ht
      have hev1 : (oneNet (N.ar c)).EvenSet (N.restr c S') := by
        rw [oneNet_evenSet_iff]
        exact (hS'.1 c)
      have hrel1 := (F₁ c).cycle_relation (fun _ => hA c) g hev1 (oneCycle hpq) hi₀
      have hlinks : (oneCycle hpq).links = N.restr c C := by
        rw [oneCycle_links]
        ext k
        simp only [Finset.mem_insert, Finset.mem_singleton, restr, Finset.mem_filter,
          Finset.mem_univ, true_and]
        constructor
        · rintro (rfl | rfl)
          · rw [hp]; exact Z.lnk_mem _
          · rw [hq]; exact Z.lnk_mem _
        · exact hr k
      rw [hlinks] at hrel1
      have hv1 : (oneNet (N.ar c)).VarOK (etaS group g.1 (N.restr c S')) :=
        varOK_of_wt_ne_zero ((oneNet _).wt_etaS_ne_zero_iff group (fun _ => hA c) g.2 _ |>.mpr hev1)
      have hv2 := (oneNet (N.ar c)).varOK_etaFlip group g.2 hev1 (oneCycle hpq) i₀
      rw [hlinks] at hv2
      rw [oneNet_wt _ hv1, oneNet_wt _ hv2] at hrel1
      have hflip : etaFlip group g.1 (N.restr c S') (N.restr c C) i₀ =
          etaFlip group g.1 S' C i₀ ∘ N.leg c := by
        funext k; simp [etaFlip, etaS, restr]
      rw [etaS_restr, hflip] at hrel1
      convert hrel1 using 3
      · unfold phi
        congr 2
        ext k
        simp only [restr, Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_symmDiff, S',
          Finset.mem_sdiff]
        have := @hZS (N.leg c k)
        tauto
      · rfl
    · push Not at hc
      have hoff : ∀ r, N.leg c r ∉ C := Z.legs_off hc
      have h1 : N.restr c S = N.restr c S' := by
        ext k; simp only [restr, Finset.mem_filter, Finset.mem_univ, true_and, S',
          Finset.mem_sdiff]
        exact ⟨fun h => ⟨h, hoff k⟩, fun h => h.1⟩
      have h2 : etaFlip group g.1 S' C i₀ ∘ N.leg c = etaS group g.1 S' ∘ N.leg c :=
        funext fun r => by simp [etaFlip, hoff r]
      rw [h1, h2, mul_comm]
  have hprod := Finset.prod_congr rfl fun c (_ : c ∈ Finset.univ) => hloc c
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib] at hprod
  simp only [wt, hvS, hvF, ↓reduceIte] at hrel hS'0
  apply mul_left_cancel₀ hS'0
  rw [hprod, hrel, mul_comm]

end Net

end SymPlGH.Hardness.Sorted.Cycles
