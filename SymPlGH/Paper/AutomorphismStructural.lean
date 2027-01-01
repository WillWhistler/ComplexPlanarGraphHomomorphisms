module

public import SymPlGH.Paper.AutomorphismDecide
public import SymPlGH.Paper.Choices.Producers

@[expose] public section

attribute [local simp] Function.swap

/-!
# The computed run of the block algorithm is a run of the structural reduction

Lemma 18.4 and Sections 20 and 40, as computed by `blockAlgorithm`. The three stages of the
algorithm produce, at the code of a zero-free block:

* the specialization of the entries (the free generators of the group of the entries sent to Fermat
  numbers, the roots of unity kept): a *purification* of the block in the sense of Section 47,
  with the multiplicative relations of the block and equal torsion values
  (`Spec.out_step_ordinary`, `Spec.out_step_sorted`);
-/

noncomputable section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly SymPlGH.Structure
  SymPlGH.GHStatement PlanarCounting.Statement SymPlGH.Paper.Choices Matrix

namespace Spec

/-! ### The specialization keeps the torsion values -/

section SameRelations

variable {n : ℕ} (z : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (U V : Matrix (Fin n) (Fin n) ℤ)
  (hUV : U * V = 1) (F : Finset (Fin n)) (htor : ∀ k ∉ F,
    IsOfFinOrder (pw z (SymPlGH.Decision.Arithmetic.col U k)))
  (hrel : ∀ v, IsRelC z v → ∀ k ∈ F, (V *ᵥ v) k = 0)
include hz hUV htor hrel

/-- **The specialization has the multiplicative relations of the entries modulo torsion, with the
same torsion values.** -/
theorem spec_torsion (v : Fin n → ℤ) :
    (IsOfFinOrder (pw z v) ↔ IsOfFinOrder (pw (spec z U V F) v)) ∧
      (IsOfFinOrder (pw z v) → pw z v = pw (spec z U V F) v) := by
  have fwd : IsOfFinOrder (pw z v) → pw (spec z U V F) v = pw z v := by
    intro h
    obtain ⟨m, hm, hmv⟩ := isOfFinOrder_iff_pow_eq_one.1 h
    have hr : IsRelC z ((m : ℤ) • v) := by
      show pw z ((m : ℤ) • v) = 1
      rw [pw_smul, zpow_natCast, hmv]
    have hF : ∀ k ∈ F, (V *ᵥ v) k = 0 := by
      intro k hk
      have := hrel _ hr k hk
      rw [Matrix.mulVec_smul, Pi.smul_apply, smul_eq_mul] at this
      exact (mul_eq_zero.1 this).resolve_left (by exact_mod_cast hm.ne')
    exact pw_spec_eq z hz U V hUV F v hF
  refine ⟨⟨fun h => fwd h ▸ h, fun h => ?_⟩, fun h => (fwd h).symm⟩
  obtain ⟨m, hm, hmv⟩ := isOfFinOrder_iff_pow_eq_one.1 h
  have hr : IsRelC (spec z U V F) ((m : ℤ) • v) := by
    show pw (spec z U V F) ((m : ℤ) • v) = 1
    rw [pw_smul, zpow_natCast, hmv]
  have hr' := (isRelC_spec_iff z hz U V hUV F htor hrel _).1 hr
  have : pw z v ^ m = 1 := by
    have e : pw z ((m : ℤ) • v) = 1 := hr'
    rwa [pw_smul, zpow_natCast] at e
  exact isOfFinOrder_iff_pow_eq_one.2 ⟨m, hm, this⟩

end SameRelations

/-- A product of entries of a table is a product of the numbers listing them. -/
theorem entryProduct_eq_pw {l r n : ℕ} (A : Fin l → Fin r → ℂ) (e : Fin l × Fin r ≃ Fin n)
    (z : Fin n → ℂ) (hz : ∀ p, z (e p) = A p.1 p.2) (v : Fin l → Fin r → ℤ) :
    entryProduct A v = pw z fun i => v (e.symm i).1 (e.symm i).2 := by
  unfold entryProduct pw
  rw [← Fintype.prod_prod_type' (fun x y => A x y ^ v x y), ← e.prod_comp]
  refine Finset.prod_congr rfl fun p _ => ?_
  simp only [Equiv.symm_apply_apply, hz]

/-- Two tables listed by numbers with the same relations and torsion values have the same
relations. -/
theorem sameRelations_of_pw {l r n : ℕ} (A B : Fin l → Fin r → ℂ) (e : Fin l × Fin r ≃ Fin n)
    (z w : Fin n → ℂ) (hz : ∀ p, z (e p) = A p.1 p.2) (hw : ∀ p, w (e p) = B p.1 p.2)
    (h : ∀ v, (IsOfFinOrder (pw z v) ↔ IsOfFinOrder (pw w v)) ∧
      (IsOfFinOrder (pw z v) → pw z v = pw w v)) :
    SameRelations A B := fun v => by
  rw [entryProduct_eq_pw A e z hz, entryProduct_eq_pw B e w hw]
  exact h _

/-- **The specialization of an ordinary block is a purification of it.** -/
theorem out_step_ordinary {q : ℕ} (c : SheetCode) (P : Presentation q)
    (hD : Denotes c (.ordinary P)) (hzf : (EdgeProblem.ordinary P).ZeroFree)
    (cert : Cert) (hv : valid c cert = true) :
    ∃ P₁ : Presentation q, Denotes (out c cert) (.ordinary P₁) ∧
      (EdgeProblem.ordinary P₁).ZeroFree ∧ (EdgeProblem.ordinary P₁).Specialized ∧
      IsPurification (EdgeProblem.ordinary P).entry (EdgeProblem.ordinary P₁).entry := by
  set S : EdgeProblem := .ordinary P with hSdef
  obtain ⟨hord, hrows, hcols, L, hL, hent⟩ := hD
  have hsize : c.size = S.rows * S.cols := by rw [SheetCode.size, hrows, hcols]
  set e := idx S c hsize
  have hzp : ∀ p : Fin S.rows × Fin S.cols, c.z (e p) = c.entry p.1 p.2 := by
    intro p
    have hc' : 0 < S.cols := Fin.pos p.2
    have h1 : ((p.2 : ℕ) + S.cols * p.1) / S.cols = p.1 := by
      rw [Nat.add_mul_div_left _ _ hc', Nat.div_eq_of_lt p.2.isLt, zero_add]
    have h2 : ((p.2 : ℕ) + S.cols * p.1) % S.cols = p.2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
    rw [SheetCode.z, idx_val, hcols, h1, h2]
  have hgood : ∀ i < c.size, NumC.Good (envOf L) (c.z i) ∧ NumC.val (envOf L) (c.z i) ≠ 0 := by
    intro i hi
    obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
    have hi' : i = e p := by rw [hp]
    rw [hi', hzp]
    obtain ⟨g, v⟩ := hent p.1 p.2
    exact ⟨g, by rw [← v]; exact hzf _ _⟩
  set z := zval c L
  have hzS : ∀ p, z (e p) = S.entry p.1 p.2 := by
    intro p
    show NumC.val _ (c.z (e p)) = _
    rw [hzp, (hent p.1 p.2).2]
  obtain ⟨hUV, hrel, htor⟩ := valid_sound hL hgood cert hv
  set U := toMat c.size cert.2.1
  set V := toMat c.size cert.2.2.1
  set F := toF c.size cert.2.2.2
  have hz := zval_ne_zero hgood
  have hsame := isRelC_spec_iff z hz U V hUV F htor hrel
  have htors := spec_torsion z hz U V hUV F htor hrel
  set w := spec z U V F
  have hsame : ∀ v, IsRelC w v ↔ IsRelC z v := hsame
  have hout : ∀ (x : Fin S.rows) (y : Fin S.cols),
      NumC.Good (envOf L) ((out c cert).entry x y) ∧
        NumC.val (envOf L) ((out c cert).entry x y) = w (e (x, y)) := by
    intro x y
    have hx : (x : ℕ) < c.rows := by rw [hrows]; exact x.isLt
    have hy : (y : ℕ) < c.cols := by rw [hcols]; exact y.isLt
    rw [out_entry c cert hx hy]
    have hi : (x : ℕ) * c.cols + y = e (x, y) := by rw [idx_val, hcols]; ring
    rw [hi]
    exact specN_spec hgood cert _
  have hden : ∀ (T : EdgeProblem) (ho : T.isOrdinary = S.isOrdinary) (hr : T.rows = S.rows)
      (hc : T.cols = S.cols), (∀ x y, T.entry x y = w (e (Fin.cast hr x, Fin.cast hc y))) →
      Denotes (out c cert) T := by
    intro T ho hr hc hT
    refine ⟨by rw [ho]; exact hord, by rw [hr]; exact hrows, by rw [hc]; exact hcols, L, hL,
      fun x y => ?_⟩
    obtain ⟨g, v⟩ := hout (Fin.cast hr x) (Fin.cast hc y)
    exact ⟨g, (hT x y).trans v.symm⟩
  have hsplit : ∀ i, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ w i = φ * q :=
    spec_split z U V F htor
  have hne : ∀ i, w i ≠ 0 := spec_ne_zero z hz U V F
  set ι := P.field.complexEmbedding
  let a : Fin c.size → P.field.K := fun i => P.interaction.table (e.symm i).1 (e.symm i).2
  have hza : z = fun i => ι (a i) := by
    funext i
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [hzS]
    simp [a, EdgeProblem.entry, ι, S]
  have hw : ∀ i, w i = ι (specK a U V F i) := fun i => by
    rw [map_specK]; simp only [w, hza]
  have hsymm : ∀ x y : Fin q, specK a U V F (e (x, y)) = specK a U V F (e (y, x)) := by
    intro x y
    apply ι.injective
    rw [← hw, ← hw]
    refine pair_rel z w hz hne hsame _ _ ?_
    rw [hzS (x, y), hzS (y, x)]
    exact congrArg ι (P.interaction.symmetric x y)
  let N : SymPlGH.GHStatement.SymmetricInteraction P.field.K _ :=
    ⟨fun x y => specK a U V F (e (x, y)), fun x y => hsymm x y⟩
  refine ⟨{ P with interaction := N }, ?_, ?_, ?_, ?_⟩
  · exact hden _ rfl rfl rfl fun x y => by
      show ι (specK a U V F (e (x, y))) = _
      rw [← hw]; rfl
  · intro x y
    show ι (specK a U V F (e (x, y))) ≠ 0
    rw [← hw]; exact hne _
  · intro x y
    show ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ ι (specK a U V F (e (x, y))) = φ * q
    rw [← hw]; exact hsplit _
  · refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
    · show ι (specK a U V F (e (x, y))) ≠ 0
      rw [← hw]; exact hne _
    · show ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ ι (specK a U V F (e (x, y))) = φ * q
      rw [← hw]; exact hsplit _
    · refine sameRelations_of_pw _ _ e z w (fun p => hzS p) (fun p => ?_) htors
      show w (e p) = ι (specK a U V F (e (p.1, p.2)))
      rw [hw]

/-- **The specialization of a rectangular block is a purification of it.** -/
theorem out_step_sorted {l r : ℕ} (c : SheetCode) (Fld : ExactFieldPresentation)
    (B : Fin l → Fin r → Fld.K) (hD : Denotes c (.sorted Fld B))
    (hzf : (EdgeProblem.sorted Fld B).ZeroFree) (cert : Cert) (hv : valid c cert = true) :
    ∃ B₁ : Fin l → Fin r → Fld.K, Denotes (out c cert) (.sorted Fld B₁) ∧
      (EdgeProblem.sorted Fld B₁).ZeroFree ∧ (EdgeProblem.sorted Fld B₁).Specialized ∧
      IsPurification (EdgeProblem.sorted Fld B).entry (EdgeProblem.sorted Fld B₁).entry := by
  set S : EdgeProblem := .sorted Fld B with hSdef
  obtain ⟨hord, hrows, hcols, L, hL, hent⟩ := hD
  have hsize : c.size = S.rows * S.cols := by rw [SheetCode.size, hrows, hcols]
  set e := idx S c hsize
  have hzp : ∀ p : Fin S.rows × Fin S.cols, c.z (e p) = c.entry p.1 p.2 := by
    intro p
    have hc' : 0 < S.cols := Fin.pos p.2
    have h1 : ((p.2 : ℕ) + S.cols * p.1) / S.cols = p.1 := by
      rw [Nat.add_mul_div_left _ _ hc', Nat.div_eq_of_lt p.2.isLt, zero_add]
    have h2 : ((p.2 : ℕ) + S.cols * p.1) % S.cols = p.2 := by
      rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
    rw [SheetCode.z, idx_val, hcols, h1, h2]
  have hgood : ∀ i < c.size, NumC.Good (envOf L) (c.z i) ∧ NumC.val (envOf L) (c.z i) ≠ 0 := by
    intro i hi
    obtain ⟨p, hp⟩ := e.surjective ⟨i, hi⟩
    have hi' : i = e p := by rw [hp]
    rw [hi', hzp]
    obtain ⟨g, v⟩ := hent p.1 p.2
    exact ⟨g, by rw [← v]; exact hzf _ _⟩
  set z := zval c L
  have hzS : ∀ p, z (e p) = S.entry p.1 p.2 := by
    intro p
    show NumC.val _ (c.z (e p)) = _
    rw [hzp, (hent p.1 p.2).2]
  obtain ⟨hUV, hrel, htor⟩ := valid_sound hL hgood cert hv
  set U := toMat c.size cert.2.1
  set V := toMat c.size cert.2.2.1
  set F := toF c.size cert.2.2.2
  have hz := zval_ne_zero hgood
  have htors := spec_torsion z hz U V hUV F htor hrel
  set w := spec z U V F
  have hout : ∀ (x : Fin S.rows) (y : Fin S.cols),
      NumC.Good (envOf L) ((out c cert).entry x y) ∧
        NumC.val (envOf L) ((out c cert).entry x y) = w (e (x, y)) := by
    intro x y
    have hx : (x : ℕ) < c.rows := by rw [hrows]; exact x.isLt
    have hy : (y : ℕ) < c.cols := by rw [hcols]; exact y.isLt
    rw [out_entry c cert hx hy]
    have hi : (x : ℕ) * c.cols + y = e (x, y) := by rw [idx_val, hcols]; ring
    rw [hi]
    exact specN_spec hgood cert _
  have hden : ∀ (T : EdgeProblem) (ho : T.isOrdinary = S.isOrdinary) (hr : T.rows = S.rows)
      (hc : T.cols = S.cols), (∀ x y, T.entry x y = w (e (Fin.cast hr x, Fin.cast hc y))) →
      Denotes (out c cert) T := by
    intro T ho hr hc hT
    refine ⟨by rw [ho]; exact hord, by rw [hr]; exact hrows, by rw [hc]; exact hcols, L, hL,
      fun x y => ?_⟩
    obtain ⟨g, v⟩ := hout (Fin.cast hr x) (Fin.cast hc y)
    exact ⟨g, (hT x y).trans v.symm⟩
  have hsplit : ∀ i, ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ w i = φ * q :=
    spec_split z U V F htor
  have hne : ∀ i, w i ≠ 0 := spec_ne_zero z hz U V F
  set ι := Fld.complexEmbedding
  let a : Fin c.size → Fld.K := fun i => B (e.symm i).1 (e.symm i).2
  have hza : z = fun i => ι (a i) := by
    funext i
    obtain ⟨p, rfl⟩ := e.surjective i
    rw [hzS]
    simp [a, EdgeProblem.entry, ι, S]
  have hw : ∀ i, w i = ι (specK a U V F i) := fun i => by
    rw [map_specK]; simp only [w, hza]
  let B' : Fin l → Fin r → Fld.K := fun x y => specK a U V F (e (x, y))
  refine ⟨B', ?_, ?_, ?_, ?_⟩
  · exact hden _ rfl rfl rfl fun x y => by
      show ι (specK a U V F (e (x, y))) = _
      rw [← hw]; rfl
  · intro x y
    show ι (specK a U V F (e (x, y))) ≠ 0
    rw [← hw]; exact hne _
  · intro x y
    show ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ ι (specK a U V F (e (x, y))) = φ * q
    rw [← hw]; exact hsplit _
  · refine ⟨fun x y => ?_, fun x y => ?_, ?_⟩
    · show ι (specK a U V F (e (x, y))) ≠ 0
      rw [← hw]; exact hne _
    · show ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ ι (specK a U V F (e (x, y))) = φ * q
      rw [← hw]; exact hsplit _
    · refine sameRelations_of_pw _ _ e z w (fun p => hzS p) (fun p => ?_) htors
      show w (e p) = ι (specK a U V F (e (p.1, p.2)))
      rw [hw]

end Spec

/-! ### The lift stage computes a lift -/

/-- A lift read on renumbered copies. -/
def relabelOrdinaryLift {q : ℕ} {B : Fin q → Fin q → ℂ} (L : OrdinaryLiftData B) {m' : ℕ}
    (π : Fin m' ≃ Fin L.m) : OrdinaryLiftData B where
  m := m'
  E := L.E ∘ π
  onto := L.onto.comp π.surjective
  k := L.k
  power := L.power
  c := L.c
  c_pos := L.c_pos
  mult := fun x => by
    have h : (Finset.univ.filter fun i => (L.E ∘ π) i = x).card =
        (Finset.univ.filter fun i => L.E i = x).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (π.subtypeEquiv (p := fun i => (L.E ∘ π) i = x)
        (q := fun j => L.E j = x) fun _ => Iff.rfl)
    rw [h]
    exact L.mult x
  t := L.t
  t_pos := L.t_pos
  t_norm := L.t_norm

/-- A two-shore lift read on renumbered copies. -/
def relabelLift {l r : ℕ} {B : Fin l → Fin r → ℂ} (L : LiftData B) {m' n' : ℕ}
    (π : Fin m' ≃ Fin L.m) (π' : Fin n' ≃ Fin L.n) : LiftData B where
  m := m'
  n := n'
  E := L.E ∘ π
  E' := L.E' ∘ π'
  onto := L.onto.comp π.surjective
  onto' := L.onto'.comp π'.surjective
  k := L.k
  power := L.power
  c := L.c
  c' := L.c'
  c_pos := L.c_pos
  c'_pos := L.c'_pos
  mult := fun x => by
    have h : (Finset.univ.filter fun i => (L.E ∘ π) i = x).card =
        (Finset.univ.filter fun i => L.E i = x).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (π.subtypeEquiv (p := fun i => (L.E ∘ π) i = x)
        (q := fun j => L.E j = x) fun _ => Iff.rfl)
    rw [h]
    exact L.mult x
  mult' := fun y => by
    have h : (Finset.univ.filter fun j => (L.E' ∘ π') j = y).card =
        (Finset.univ.filter fun j => L.E' j = y).card := by
      rw [← Fintype.card_subtype, ← Fintype.card_subtype]
      exact Fintype.card_congr (π'.subtypeEquiv (p := fun j => (L.E' ∘ π') j = y)
        (q := fun j => L.E' j = y) fun _ => Iff.rfl)
    rw [h]
    exact L.mult' y
  t := L.t
  t' := L.t'
  t_pos := L.t_pos
  t'_pos := L.t'_pos
  t_norm := L.t_norm
  t'_norm := L.t'_norm

namespace Lift

/-- **The lift step in sorted mode, with the lift.** -/
theorem sorted_step_lift {l r : ℕ} (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K)
    (c : SheetCode) (m : List (List (ℕ × ℕ))) (hD : DenotesM (c, m) (.sorted F B))
    (inh : (EdgeProblem.sorted F B).Inhabited) (zf : (EdgeProblem.sorted F B).ZeroFree)
    (sp : (EdgeProblem.sorted F B).Specialized) (pass : (EdgeProblem.sorted F B).M1Pass)
    (k : ℕ) (hk : LiftPower (EdgeProblem.sorted F B).entry k) :
    ∃ (Lf : LiftData (EdgeProblem.sorted F B).entry) (X : Fin Lf.m → Fin Lf.n → F.K),
      Denotes (liftCode (c, m) k) (.sorted F X) ∧ (EdgeProblem.sorted F X).Lifted ∧
        (EdgeProblem.sorted F X).entry = Lf.table := by
  obtain ⟨⟨hord, hrows, hcols, L, hL, hent⟩, hmod⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = l at hrows
  change r' = r at hcols
  change o = false at hord
  subst hrows hcols hord
  let I : SortedLift.Input l' r' := ⟨F, B, inh.1, inh.2, zf, sp, pass.2⟩
  have hL' : List.Forall₂ Describes vs L := hL
  have hT : M1.Table (false, (l', r'), vs, es) L I.rows.A := fun x y => hent x y
  have hM : M1.Moduli (false, (l', r'), vs, es) m I.rows.A := fun x y => hmod x y
  have hz : ∀ x y, I.rows.A x y ≠ 0 := fun x y => zf x y
  have hTt : M1.Table (transC (false, (l', r'), vs, es)) L I.cols.A := table_transC hT
  have hMt : M1.Moduli (transC (false, (l', r'), vs, es)) (transM m l' r') I.cols.A :=
    moduli_transC hM
  have hzt : ∀ y x, I.cols.A y x ≠ 0 := fun y x => hz x y
  have hmR : ∀ x y, I.rows.ρ x y = LiftRat.qPair (modAt m x y) := fun x y =>
    rho_of_norm (I.rows.norm_A x y) (hM x y).2.2
  have hmC : ∀ y x, I.cols.ρ y x = LiftRat.qPair (modAt (transM m l' r') y x) := fun y x =>
    rho_of_norm (I.cols.norm_A y x) (hMt y x).2.2
  obtain ⟨hlift, htr, hblock⟩ := sortedLift_atPower I k hk pass.1
  -- the copies
  have hcolsL : colsL (false, (l', r'), vs, es) m k =
    LiftRat.copyList (transM m l' r') r' l' k := rfl
  have hrowsL : rowsL (false, (l', r'), vs, es) m k = LiftRat.copyList m l' r' k := rfl
  have hrowsLt : ∀ x ∈ rowsL (false, (l', r'), vs, es) m k, x < l' := fun x hx => by
    rw [hrowsL] at hx; exact mem_copyList_lt _ _ _ _ hx
  have hcolsLt : ∀ y ∈ colsL (false, (l', r'), vs, es) m k, y < r' := fun y hy => by
    rw [hcolsL] at hy; exact mem_copyList_lt _ _ _ _ hy
  obtain ⟨π, hπ⟩ := relabel_of_counts (n := l') (rowsL (false, (l', r'), vs, es) m k) hrowsLt
    (I.rows.E k (I.copiesL k)) (fun x => I.rows.νAt k (I.rows.levIdx x))
    (fun x => by rw [hrowsL, count_copyList _ _ _ _ _ x.isLt]; exact nu_eq I.rows m hmR k x)
    (fun x => by
      have h := I.rows.card_copies k (I.copiesL k) (· = x)
      rw [Finset.sum_eq_single x] at h
      · simp only [ite_true] at h
        convert h
      · intro b _ hb; simp [hb]
      · simp)
  obtain ⟨π', hπ'⟩ := relabel_of_counts (n := r') (colsL (false, (l', r'), vs, es) m k) hcolsLt
    (I.cols.E k (I.copiesR k)) (fun y => I.cols.νAt k (I.cols.levIdx y))
    (fun y => by rw [hcolsL, count_copyList _ _ _ _ _ y.isLt]; exact nu_eq I.cols _ hmC k y)
    (fun y => by
      have h := I.cols.card_copies k (I.copiesR k) (· = y)
      rw [Finset.sum_eq_single y] at h
      · simp only [ite_true] at h
        convert h
      · intro b _ hb; simp [hb]
      · simp)
  refine ⟨relabelLift (SymPlGH.Paper.Choices.SortedLift.liftData I k hk) π π',
    fun i j => (I.liftPres k 0).block (π i) (π' j), ?_, ?_, ?_⟩
  · -- the code denotes the renumbered lift
    refine ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩
    have hi : (i : ℕ) < (rowsL (false, (l', r'), vs, es) m k).length := i.isLt
    have hj : (j : ℕ) < (colsL (false, (l', r'), vs, es) m k).length := j.isLt
    rw [liftCode_entry ((false, (l', r'), vs, es), m) k hi hj]
    let x : Fin l' := ⟨_, hrowsLt _ (List.getElem_mem hi)⟩
    let y : Fin r' := ⟨_, hcolsLt _ (List.getElem_mem hj)⟩
    have hwC : wC (false, (l', r'), vs, es) m y = wN (transC (false, (l', r'), vs, es))
      (transM m l' r') y := rfl
    change NumC.Good _ (NumC.mul (NumC.mul (SheetCode.entry (false, (l', r'), vs, es) x y)
      (wN (false, (l', r'), vs, es) m x)) (wC (false, (l', r'), vs, es) m y)) ∧ _ = NumC.val _
        (NumC.mul (NumC.mul (SheetCode.entry (false, (l', r'), vs, es) x y)
          (wN (false, (l', r'), vs, es) m x)) (wC (false, (l', r'), vs, es) m y))
    rw [hwC]
    -- the reference rows
    obtain ⟨hx1, hxp, hxl⟩ := refRow_prop (c := (false, (l', r'), vs, es)) hL' hT hM hz inh.2
      inh.1 x (by
      obtain ⟨x', hp, hl⟩ := I.rows.exists_level_in_class ⟨0, inh.1⟩ x
      have e : rowLevel I.rows.A x' = rowLevel I.rows.A x := by
        rw [I.rows.rowLevel_eq, I.rows.rowLevel_eq, hl]
      exact ⟨x', hp, e⟩)
    obtain ⟨hy1, hyp, hyl⟩ := refRow_prop (c := transC (false, (l', r'), vs, es)) hL' hTt hMt
      hzt inh.1 inh.2 y (by
        obtain ⟨y', hp, hl⟩ := I.cols.exists_level_in_class ⟨0, inh.2⟩ y
        have e : rowLevel I.cols.A y' = rowLevel I.cols.A y := by
          rw [I.cols.rowLevel_eq, I.cols.rowLevel_eq, hl]
        exact ⟨y', hp, e⟩)
    have bx : I.rows.base x = LiftRat.qPair (modAt m (refRow (false, (l', r'), vs, es) m x) 0) /
        LiftRat.qPair (modAt m 0 0) := by
      have hxl' : rowLevel I.rows.A ⟨_, hx1⟩ = rowLevel I.rows.A x := hxl
      rw [I.rows.rowLevel_eq, I.rows.rowLevel_eq] at hxl'
      rw [base_eq I.rows x ⟨_, hx1⟩ hxp (by exact_mod_cast hxl')]
      rw [hmR, hmR]; rfl
    have byy : I.cols.base y = LiftRat.qPair (modAt (transM m l' r')
        (refRow (transC (false, (l', r'), vs, es)) (transM m l' r') y) 0) /
        LiftRat.qPair (modAt (transM m l' r') 0 0) := by
      have hyl' : rowLevel I.cols.A ⟨_, hy1⟩ = rowLevel I.cols.A y := hyl
      rw [I.cols.rowLevel_eq, I.cols.rowLevel_eq] at hyl'
      rw [base_eq I.cols y ⟨_, hy1⟩ hyp (by exact_mod_cast hyl')]
      rw [hmC, hmC]; rfl
    obtain ⟨gx, vx⟩ := val_wN (envOf L) (false, (l', r'), vs, es) m x (hM ⟨0, inh.1⟩ ⟨0, inh.2⟩).2.1
      (hM ⟨_, hx1⟩ ⟨0, inh.2⟩).1
    obtain ⟨gy, vy⟩ := val_wN (envOf L) (transC (false, (l', r'), vs, es)) (transM m l' r') y
      (hMt ⟨0, inh.2⟩ ⟨0, inh.1⟩).2.1 (hMt ⟨_, hy1⟩ ⟨0, inh.1⟩).1
    refine ⟨NumC.good_mul _ (NumC.good_mul _ (hT x y).1 gx) gy, ?_⟩
    rw [NumC.val_mul, NumC.val_mul, vx, vy, ← (hT x y).2, ← bx, ← byy]
    change I.F.complexEmbedding ((I.liftPres k 0).block (π i) (π' j)) = _
    rw [hblock, copyTable]
    erw [hπ i, hπ' j]
    rfl
  · -- the renumbered lift is lifted
    have := liftedTable_relabel _ π.symm π'.symm hlift
    change LiftedTable (fun i j => F.complexEmbedding ((I.liftPres k 0).block (π i) (π' j)))
    convert this using 1
    funext i j
    simp only [relabelTable, Equiv.symm_symm]
    rfl

  · funext i j
    show I.F.complexEmbedding ((I.liftPres k 0).block (π i) (π' j)) =
      (SymPlGH.Paper.Choices.SortedLift.liftData I k hk).table (π i) (π' j)
    rw [SymPlGH.Paper.Choices.SortedLift.liftData_table]
    rfl

/-- **The lift step in ordinary mode, with the lift**: the lift code denotes the table of a lift of
the purified block in the sense of Section 47. -/
theorem ordinary_step_lift {q : ℕ} (P : Presentation q)
    (c : SheetCode) (m : List (List (ℕ × ℕ))) (hD : DenotesM (c, m) (.ordinary P))
    (inh : (EdgeProblem.ordinary P).Inhabited) (zf : (EdgeProblem.ordinary P).ZeroFree)
    (sp : (EdgeProblem.ordinary P).Specialized) (pass : (EdgeProblem.ordinary P).M1Pass)
    (k : ℕ) (hk : LiftPower (EdgeProblem.ordinary P).entry k) :
    ∃ (Lf : OrdinaryLiftData (EdgeProblem.ordinary P).entry) (X : Presentation Lf.m),
      Denotes (liftCode (c, m) k) (.ordinary X) ∧ (EdgeProblem.ordinary X).Lifted ∧
        (EdgeProblem.ordinary X).entry = Lf.table := by
  obtain ⟨⟨hord, hrows, hcols, L, hL, hent⟩, hmod⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = q at hrows
  change r' = q at hcols
  change o = true at hord
  subst hrows hcols hord
  let I : OrdinaryLift.Input r' := ⟨P, inh.1, zf, sp, pass.2, k, hk⟩
  have hL' : List.Forall₂ Describes vs L := hL
  have hT : M1.Table (true, (r', r'), vs, es) L I.A := fun x y => hent x y
  have hM : M1.Moduli (true, (r', r'), vs, es) m I.A := fun x y => hmod x y
  have hz : ∀ x y, I.A x y ≠ 0 := fun x y => zf x y
  have hmR : ∀ x y, I.ρ x y = LiftRat.qPair (modAt m x y) := fun x y =>
    rho_of_norm (I.norm_A x y) (hM x y).2.2
  have hrowsL : rowsL (true, (r', r'), vs, es) m k = LiftRat.copyList m r' r' k := rfl
  have hcolsL : colsL (true, (r', r'), vs, es) m k = rowsL (true, (r', r'), vs, es) m k := rfl
  have hrowsLt : ∀ x ∈ rowsL (true, (r', r'), vs, es) m k, x < r' := fun x hx => by
    rw [hrowsL] at hx; exact mem_copyList_lt _ _ _ _ hx
  obtain ⟨π, hπ⟩ := relabel_of_counts (n := r') (rowsL (true, (r', r'), vs, es) m k) hrowsLt
    I.E (fun x => I.ν (I.levIdx x))
    (fun x => by rw [hrowsL, count_copyList _ _ _ _ _ x.isLt]; exact ord_nu_eq I m hmR x)
    (fun x => by
      have h := I.card_copies (· = x)
      rw [Finset.sum_eq_single x] at h
      · simp only [ite_true] at h
        convert h
      · intro b _ hb; simp [hb]
      · simp)
  let X : Presentation (rowsL (true, (r', r'), vs, es) m k).length :=
    { field := I.lift.field, interaction := ⟨fun i j => I.lift.interaction.table (π i) (π j),
      fun _ _ => I.lift.interaction.symmetric _ _⟩ }
  refine ⟨relabelOrdinaryLift (SymPlGH.Paper.Choices.OrdinaryLift.liftData I) π, X, ?_, ?_, ?_⟩
  · refine ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩
    have hi : (i : ℕ) < (rowsL (true, (r', r'), vs, es) m k).length := i.isLt
    have hj : (j : ℕ) < (colsL (true, (r', r'), vs, es) m k).length := j.isLt
    rw [liftCode_entry ((true, (r', r'), vs, es), m) k hi hj]
    let x : Fin r' := ⟨_, hrowsLt _ (List.getElem_mem hi)⟩
    let y : Fin r' := ⟨_, hrowsLt _ (List.getElem_mem
      (show (j : ℕ) < (rowsL (true, (r', r'), vs, es) m k).length from hj))⟩
    change NumC.Good _ (NumC.mul (NumC.mul (SheetCode.entry (true, (r', r'), vs, es) x y)
      (wN (true, (r', r'), vs, es) m x)) (wN (true, (r', r'), vs, es) m y)) ∧ _ = NumC.val _
        (NumC.mul (NumC.mul (SheetCode.entry (true, (r', r'), vs, es) x y)
          (wN (true, (r', r'), vs, es) m x)) (wN (true, (r', r'), vs, es) m y))
    have href : ∀ z : Fin r', ∃ h : refRow (true, (r', r'), vs, es) m z < r',
        RowsProportional I.A ⟨_, h⟩ I.y0 ∧ rowLevel I.A ⟨_, h⟩ = rowLevel I.A z := fun z =>
      refRow_prop (c := (true, (r', r'), vs, es)) hL' hT hM hz inh.2 inh.1 z (by
        obtain ⟨x', hc, hl⟩ := I.exists_level_in_class I.y0 z
        have e : rowLevel I.A x' = rowLevel I.A z := by rw [I.rowLevel_eq, I.rowLevel_eq, hl]
        exact ⟨x', (I.rowsProportional_iff_class _ _).2 hc, e⟩)
    have bz : ∀ z : Fin r', I.base z = LiftRat.qPair
      (modAt m (refRow (true, (r', r'), vs, es) m z) 0) /
        LiftRat.qPair (modAt m 0 0) := fun z => by
      obtain ⟨h1, hp, hl⟩ := href z
      have hq : rowLevel I.A ⟨_, h1⟩ = rowLevel I.A z := hl
      rw [I.rowLevel_eq, I.rowLevel_eq] at hq
      rw [ord_base_eq I z ⟨_, h1⟩ hp (by exact_mod_cast hq), hmR, hmR]; rfl
    have gw : ∀ z : Fin r', NumC.Good (envOf L) (wN (true, (r', r'), vs, es) m z) ∧
        NumC.val (envOf L) (wN (true, (r', r'), vs, es) m z) = I.w z := fun z => by
      obtain ⟨h1, -, -⟩ := href z
      obtain ⟨g, v⟩ := val_wN (envOf L) (true, (r', r'), vs, es) m z (hM ⟨0, inh.1⟩ ⟨0, inh.1⟩).2.1
        (hM ⟨_, h1⟩ ⟨0, inh.1⟩).1
      exact ⟨g, by rw [v, ← bz]; rfl⟩
    refine ⟨NumC.good_mul _ (NumC.good_mul _ (hT x y).1 (gw x).1) (gw y).1, ?_⟩
    rw [NumC.val_mul, NumC.val_mul, (gw x).2, (gw y).2, ← (hT x y).2]
    have e := congrFun (congrFun I.lift_entry (π i)) (π j)
    refine Eq.trans e ?_
    rw [copyTable]
    erw [hπ i, hπ j]
    rfl
  · have := liftedTable_relabel _ π.symm π.symm (I.lifted pass.1)
    change LiftedTable (fun i j => I.lift.field.complexEmbedding
      (I.lift.interaction.table (π i) (π j)))
    convert this using 1
    funext i j
    simp only [relabelTable, Equiv.symm_symm]
    rfl
  · funext i j
    show I.lift.field.complexEmbedding (I.lift.interaction.table (π i) (π j)) =
      (SymPlGH.Paper.Choices.OrdinaryLift.liftData I).table (π i) (π j)
    rw [SymPlGH.Paper.Choices.OrdinaryLift.liftData_table]
    rfl

end Lift

/-! ### The sheet stage -/

namespace Sheet

open SymPlGH.Decision.Arithmetic SymPlGH.FiniteType

/-- **A rejection of the sheet stage means that the lift has no reduced presentation in its
mode.** -/
theorem not_m2Pass_of_run_none {c : SheetCode} {S : EdgeProblem} (hD : Denotes c S)
    (lifted : S.Lifted) (h : run c = none) : ¬ S.M2Pass := by
  intro hm
  obtain ⟨g, hg, hp⟩ := pass_of_m2Pass hD lifted hm
  cases hf : findShape c with
  | none =>
    have := findShape_none hf g hg
    rw [hp] at this
    exact Bool.noConfusion this
  | some g' =>
    have hgate := gate_of_found hD lifted (findShape_some hf).2
    rw [run, hf, Option.bind_some, hgate] at h
    cases h

/-- **The sheet step in sorted mode, with the presentation.** -/
theorem sorted_sheet_step_form {l r : ℕ}
    (F : ExactFieldPresentation) (B : Fin l → Fin r → F.K) (c : SheetCode) (g : Shape)
    (hD : Denotes c (.sorted F B)) (lifted : (EdgeProblem.sorted F B).Lifted)
    (hp : passB c g = true) :
    ∃ T : EdgeProblem, Denotes (zeroCode c g) T ∧ T.IsSheet ∧
      ∃ G : GridPresentation (EdgeProblem.sorted F B).entry, G.Reduced ∧
        (T.FRT ↔ SortedFRT (G.sheet (fun _ => false) fun _ => false)) := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = l at hrows
  change r' = r at hcols
  change o = false at hord
  subst hrows hcols hord
  have hN := Nt_pos (false, (l', r'), vs, es)
  have hA : ∀ (x : Fin (EdgeProblem.sorted F B).rows) (y : Fin (EdgeProblem.sorted F B).cols),
      (EdgeProblem.sorted F B).entry x y =
      (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (false, (l', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  have hd' : Disc (EdgeProblem.sorted F B).rows (EdgeProblem.sorted F B).cols false g := hd
  replace hsem : Sem (fun x y : ℕ => NumC.val (envOf L)
    (SheetCode.entry (false, (l', r'), vs, es) x y))
      (EdgeProblem.sorted F B).rows (EdgeProblem.sorted F B).cols (Nt (false, (l', r'), vs, es))
        false g u := hsem
  let G : GridPresentation (EdgeProblem.sorted F B).entry := gridOf hN hA hd' hsem
  let E : Fin (zRows l' g).length → Fin (EdgeProblem.sorted F B).rows :=
    flE l' (fun x => decide (g.lw x = 0))
  let E' : Fin (zCols r' g).length → Fin (EdgeProblem.sorted F B).cols :=
    flE r' (fun y => decide (g.rw y = 0))
  obtain ⟨π, hπ⟩ := exists_zeroRow_equiv G E (flE_injective _ _) (zero_word hN hA hd' hsem)
    (zero_onto hN hA hd' hsem)
  obtain ⟨π', hπ'⟩ := exists_zeroCol_equiv G E' (flE_injective _ _) (zero_word' hN hA hd' hsem)
    (zero_onto' hN hA hd' hsem)
  have key : ∀ (i : Fin (zRows l' g).length) (j : Fin (zCols r' g).length),
      (EdgeProblem.sorted F B).entry (EdgeProblem.zeroRow G (π i)) (EdgeProblem.zeroCol G (π' j)) =
        (EdgeProblem.sorted F B).entry (E i) (E' j) := fun i j =>
    congrArg₂ (EdgeProblem.sorted F B).entry (hπ i) (hπ' j)
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  let X : Fin (zRows l' g).length → Fin (zCols r' g).length → F.K := fun i j =>
    B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
      (EdgeProblem.zeroCol (S := .sorted F B) G (π' j))
  let e : Fin (zRows l' g).length ≃ {x // G.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨E i, zero_word hN hA hd' hsem i⟩)
      ⟨fun i j h => flE_injective _ _ (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := zero_onto hN hA hd' hsem x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  let e' : Fin (zCols r' g).length ≃ {y // G.rightWord y = fun _ => false} :=
    Equiv.ofBijective (fun j => ⟨E' j, zero_word' hN hA hd' hsem j⟩)
      ⟨fun i j h => flE_injective _ _ (congrArg Subtype.val h), fun y => by
        obtain ⟨j, hj⟩ := zero_onto' hN hA hd' hsem y.1 y.2
        exact ⟨j, Subtype.ext hj⟩⟩
  have hfrt : (EdgeProblem.sorted F X).FRT ↔ SortedFRT
    (G.sheet (fun _ => false) fun _ => false) := by
    show SortedFRT (Matrix.of X) ↔ _
    rw [← sortedFRT_map_iff (Matrix.of X) F.complexEmbedding,
      ← SymPlGH.Paper.Choices.sortedFRT_submatrix_iff _ e e']
    have hm : (Matrix.of X).map F.complexEmbedding =
        (G.sheet (fun _ => false) fun _ => false).submatrix e e' := by
      ext i j
      exact key i j
    rw [hm]
  refine ⟨.sorted F X, ⟨rfl, rfl, rfl, L, hL, fun i j => ?_⟩, ?_, G,
    gridOf_reduced hN hA hd' hsem, hfrt⟩
  · rw [zeroCode_entry _ g i.2 j.2]
    exact ⟨(hent (E i) (E' j)).1, (key i j).trans (hent (E i) (E' j)).2⟩
  · have L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ E (flE_injective _ _)
      (zero_word hN hA hd' hsem) (zero_onto hN hA hd' hsem) E' (flE_injective _ _)
      (zero_word' hN hA hd' hsem) (zero_onto' hN hA hd' hsem)
    have hfun : (fun i j => F.complexEmbedding (B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
        (EdgeProblem.zeroCol (S := .sorted F B) G (π' j)))) =
        fun i j => (EdgeProblem.sorted F B).entry (E i) (E' j) := by
      funext i j
      rw [hπ, hπ']
      rfl
    change Nonempty (PeriodicLift fun i j => F.complexEmbedding
      (B (EdgeProblem.zeroRow (S := .sorted F B) G (π i))
        (EdgeProblem.zeroCol (S := .sorted F B) G (π' j))))
    rw [hfun]
    exact ⟨L0⟩


/-- **The sheet step in ordinary mode, with the presentation**: the output is the zero sheet of a
reduced ordinary presentation of the lift, renumbered, and its finite raw type is that of the zero
sheet. -/
theorem ordinary_sheet_step_form {q : ℕ} (P : Presentation q) (c : SheetCode) (g : Shape)
    (hD : Denotes c (.ordinary P)) (lifted : (EdgeProblem.ordinary P).Lifted)
    (hp : passB c g = true) :
    ∃ T : EdgeProblem, Denotes (zeroCode c g) T ∧ T.IsSheet ∧
      ∃ G : GridPresentation (EdgeProblem.ordinary P).entry, G.IsOrdinary ∧ G.Reduced ∧
        (T.FRT ↔ OrdinaryFRT (G.ordinarySheet fun _ => false)) := by
  obtain ⟨L, u, hL, hent, hd, hsem⟩ := shape_data hD hp
  obtain ⟨hord, hrows, hcols, -⟩ := hD
  obtain ⟨o, ⟨l', r'⟩, vs, es⟩ := c
  change l' = q at hrows
  change r' = q at hcols
  change o = true at hord
  subst hrows hcols hord
  have hN := Nt_pos (true, (r', r'), vs, es)
  have hA : ∀ (x : Fin (EdgeProblem.ordinary P).rows) (y : Fin (EdgeProblem.ordinary P).cols),
      (EdgeProblem.ordinary P).entry x y =
      (fun x y : ℕ => NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es) x y)) x y :=
    fun x y => (hent x y).2
  have hd' : Disc (EdgeProblem.ordinary P).rows (EdgeProblem.ordinary P).cols true g := hd
  replace hsem : Sem (fun x y : ℕ => NumC.val (envOf L)
    (SheetCode.entry (true, (r', r'), vs, es) x y))
      (EdgeProblem.ordinary P).rows (EdgeProblem.ordinary P).cols (Nt (true, (r', r'), vs, es))
        true g u := hsem
  have hzc : zCols r' g = zRows r' g := zCols_eq_zRows (hd' : Disc r' r' true g)
  let G : GridPresentation (EdgeProblem.ordinary P).entry := gridOf hN hA hd' hsem
  have mode : G.IsOrdinary := gridOf_isOrdinary hN hA hd' hsem
  let E : Fin (zRows r' g).length → Fin (EdgeProblem.ordinary P).rows :=
    flE r' (fun x => decide (g.lw x = 0))
  have word' : ∀ i, G.rightWord (E i) = fun _ => false := fun i => by
    rw [mode.2.1]; exact zero_word hN hA hd' hsem i
  have onto' : ∀ y, G.rightWord y = (fun _ => false) → ∃ i, E i = y := fun y hy =>
    zero_onto hN hA hd' hsem y (mode.2.1 ▸ hy)
  obtain ⟨π, hπ⟩ := exists_zeroRow_equiv G E (flE_injective _ _) (zero_word hN hA hd' hsem)
    (zero_onto hN hA hd' hsem)
  have key : ∀ (i j : Fin (zRows r' g).length),
      (EdgeProblem.ordinary P).entry (EdgeProblem.zeroRow G (π i)) (EdgeProblem.zeroRow G (π j)) =
        (EdgeProblem.ordinary P).entry (E i) (E j) := fun i j =>
    congrArg₂ (EdgeProblem.ordinary P).entry (hπ i) (hπ j)
  obtain ⟨hl, hr, -, rowU, colU, -⟩ := lifted
  let X : Presentation (zRows r' g).length :=
    { field := P.field, interaction := ⟨fun i j => P.interaction.table
      (EdgeProblem.zeroRow (S := .ordinary P) G (π i))
        (EdgeProblem.zeroRow (S := .ordinary P) G (π j)),
      fun _ _ => P.interaction.symmetric _ _⟩ }
  let e : Fin (zRows r' g).length ≃ {x // G.leftWord x = fun _ => false} :=
    Equiv.ofBijective (fun i => ⟨E i, zero_word hN hA hd' hsem i⟩)
      ⟨fun i j h => flE_injective _ _ (congrArg Subtype.val h), fun x => by
        obtain ⟨i, hi⟩ := zero_onto hN hA hd' hsem x.1 x.2
        exact ⟨i, Subtype.ext hi⟩⟩
  have hfrt : (EdgeProblem.ordinary X).FRT ↔ OrdinaryFRT (G.ordinarySheet fun _ => false) := by
    show OrdinaryFRT (Matrix.of X.interaction.table) ↔ _
    rw [← ordinaryFRT_map_iff (Matrix.of X.interaction.table) P.field.complexEmbedding,
      ← SymPlGH.Paper.Choices.ordinaryFRT_submatrix_iff _ e]
    have hm : (Matrix.of X.interaction.table).map P.field.complexEmbedding =
        (G.ordinarySheet fun _ => false).submatrix e e := by
      ext i j
      exact key i j
    rw [hm]
  refine ⟨.ordinary X, ⟨rfl, rfl, ?_, L, hL, fun i j => ?_⟩, ?_, G, mode,
    gridOf_reduced hN hA hd' hsem, hfrt⟩
  · change (zCols r' g).length = (zRows r' g).length
    rw [hzc]
  · have hj : (j : ℕ) < (zCols r' g).length := by rw [hzc]; exact j.2
    rw [zeroCode_entry _ g i.2 hj]
    change NumC.Good (envOf L) (SheetCode.entry (true, (r', r'), vs, es) ((zRows r' g).getD i 0)
      ((zCols r' g).getD j 0)) ∧ _ = NumC.val (envOf L) (SheetCode.entry (true, (r', r'), vs, es)
      ((zRows r' g).getD i 0) ((zCols r' g).getD j 0))
    rw [hzc]
    exact ⟨(hent (E i) (E j)).1, (key i j).trans (hent (E i) (E j)).2⟩
  · let L0 := G.zeroLift rowU colU ⟨0, hl⟩ ⟨0, hr⟩ E (flE_injective _ _)
      (zero_word hN hA hd' hsem) (zero_onto hN hA hd' hsem) E (flE_injective _ _) word' onto'
    obtain ⟨hc, hw, hph, hs⟩ := mode
    have OL : OrdinaryLift fun i j => (EdgeProblem.ordinary P).entry (E i) (E j) :=
      { L0 with
        class_eq := by
          funext i
          change Fintype.equivFin G.Core (G.leftCore _) = Fintype.equivFin G.Core (G.rightCore _)
          rw [hc]
        phase_eq := by
          funext i
          change G.leftPhase _ = G.rightPhase _
          rw [hph]
        core_symmetric := by
          ext a b
          change G.core _ _ = G.core _ _
          have h := congrFun (congrFun hs ((Fintype.equivFin G.Core).symm a))
            ((Fintype.equivFin G.Core).symm b)
          simpa only [Matrix.transpose_apply] using h }
    have hfun : (fun i j => P.field.complexEmbedding (P.interaction.table
        (EdgeProblem.zeroRow (S := .ordinary P) G (π i))
          (EdgeProblem.zeroRow (S := .ordinary P) G (π j)))) =
        fun i j => (EdgeProblem.ordinary P).entry (E i) (E j) := by
      funext i j
      rw [hπ, hπ]
      rfl
    change Nonempty (OrdinaryLift fun i j => P.field.complexEmbedding (P.interaction.table
      (EdgeProblem.zeroRow (S := .ordinary P) G (π i))
        (EdgeProblem.zeroRow (S := .ordinary P) G (π j))))
    rw [hfun]
    exact ⟨OL⟩


end Sheet

end SymPlGH.Decision.Run
