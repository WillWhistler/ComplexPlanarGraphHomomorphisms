module

public import SymPlGH.Decision.Run.SpecCert
public import SymPlGH.Decision.Arithmetic.SpecField
public import SymPlGH.Structure.Universal

/-!
# The specialized code and its edge

Lemma 18.4: `g` is specialized to pairwise coprime integers greater than one, for instance
distinct primes (here the Fermat numbers), keeping `φ`; in particular the purified problem reduces to the original
one, as needed to transfer hardness (Section 18). With a valid certificate (`Spec.valid`) the code `Spec.out c cert`
lists the specialized entries `∏_k gen_k ^ V k i` with `gen_k = F_k` on `F` and `z^{U e_k}` off `F`.
It denotes the edge `T` of the same mode, over the same field, whose entries are the specialized
numbers (`Spec.out_step`): `T` is inhabited, zero-free and specialized, and the transfers both ways
hold by the specialization theorems (`specialization_transfers_both`,
`sortedSpecialization_transfers_both`), since `T` has exactly the multiplicative relations of the
edge (`isRelC_spec_iff`).
-/

@[expose] public section

namespace SymPlGH.Decision.Run

open SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly Matrix
  SymPlGH.Structure.Tools

namespace Spec

/-- The generator `k`: the Fermat number on `F`, `z^{U e_k}` off `F`. -/
def genN (c : SheetCode) (U : List (List ℤ)) (F : List Bool) (k : ℕ) : NumC :=
  if F.getD k false then NumC.ofInt (target k) else colN c U k

/-- The specialized entry of index `i`. -/
def specN (c : SheetCode) (cert : Cert) (i : ℕ) : NumC :=
  NumC.prodRange c.size fun k => (genN c cert.2.1 cert.2.2.2 k, mget cert.2.2.1 k i)

/-- **The specialized code.** -/
def out (c : SheetCode) (cert : Cert) : SheetCode :=
  (c.1, (c.rows, c.cols), c.vars,
    (List.range c.rows).map fun x => (List.range c.cols).map fun y => specN c cert (x * c.cols + y))

/-- The entry `(x, y)` of the output code is the specialized number at `x · cols + y`. -/
theorem out_entry (c : SheetCode) (cert : Cert) {x y : ℕ} (hx : x < c.rows) (hy : y < c.cols) :
    (out c cert).entry x y = specN c cert (x * c.cols + y) := by
  unfold SheetCode.entry out
  simp only [SheetCode.rows, SheetCode.cols] at hx hy ⊢
  simp [List.getD_eq_getElem?_getD, hx, hy]

section Sem

variable {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L)
  (hgood : ∀ i < c.size, NumC.Good (envOf L) (c.z i) ∧ NumC.val (envOf L) (c.z i) ≠ 0)

include hgood in
/-- The generator code is defined and has the value of the specialized generator. -/
theorem genN_spec (cert : Cert) (k : Fin c.size) :
    NumC.Good (envOf L) (genN c cert.2.1 cert.2.2.2 k) ∧
      NumC.val (envOf L) (genN c cert.2.1 cert.2.2.2 k) =
        gen (zval c L) (toMat c.size cert.2.1) (toF c.size cert.2.2.2) k := by
  unfold genN gen
  by_cases hF : cert.2.2.2.getD k false = true
  · have hk : k ∈ toF c.size cert.2.2.2 := Finset.mem_filter.2 ⟨Finset.mem_univ _, hF⟩
    simp only [hF, hk, ↓reduceIte]
    exact ⟨NumC.good_ofInt _ _, by simp⟩
  · have hk : k ∉ toF c.size cert.2.2.2 := fun h => hF (Finset.mem_filter.1 h).2
    simp only [hF, hk, ↓reduceIte, Bool.false_eq_true]
    obtain ⟨g, v⟩ := colN_spec hgood cert.2.1 k
    exact ⟨g, v⟩

include hgood in
/-- Every specialized described number is well defined with value the specialization of the numbers
    of the code. -/
theorem specN_spec (cert : Cert) (i : Fin c.size) :
    NumC.Good (envOf L) (specN c cert i) ∧
      NumC.val (envOf L) (specN c cert i) =
        spec (zval c L) (toMat c.size cert.2.1) (toMat c.size cert.2.2.1) (toF c.size cert.2.2.2) i := by
  have hz := zval_ne_zero hgood
  refine ⟨NumC.good_prodRange _ _ _ fun k hk => ?_, ?_⟩
  · obtain ⟨g, v⟩ := genN_spec hgood cert ⟨k, hk⟩
    exact ⟨g, by rw [v]; exact gen_ne_zero _ hz _ _ _⟩
  · rw [specN, NumC.val_prodRange]
    have e := (Fin.prod_univ_eq_prod_range (fun k => NumC.val (envOf L)
      (genN c cert.2.1 cert.2.2.2 k) ^ mget cert.2.2.1 k i) c.size).symm
    rw [e]
    refine Finset.prod_congr rfl fun k _ => ?_
    rw [(genN_spec hgood cert k).2]
    rfl

end Sem

/-! ### The edge of the specialized code -/

/-- The index `y + cols · x` of an entry. -/
def idx (S : EdgeProblem) (c : SheetCode) (h : c.size = S.rows * S.cols) :
    Fin S.rows × Fin S.cols ≃ Fin c.size :=
  finProdFinEquiv.trans (finCongr h.symm)

/-- The index of the position `(i, j)` is `j + cols · i`. -/
theorem idx_val (S : EdgeProblem) (c : SheetCode) (h : c.size = S.rows * S.cols)
    (p : Fin S.rows × Fin S.cols) : (idx S c h p : ℕ) = p.2 + S.cols * p.1 := by
  simp [idx]

/-- Relations transported along an injective embedding and a reindexing. -/
theorem rel_iff_of {α K : Type} [Fintype α] [Field K] (ι : K →+* ℂ) {n : ℕ} (e : α ≃ Fin n)
    (A : α → K) (z : Fin n → ℂ) (hz : ∀ p, z (e p) = ι (A p)) (v : α → ℤ) :
    ∏ p, A p ^ v p = 1 ↔ IsRelC z (fun i => v (e.symm i)) := by
  unfold IsRelC
  rw [← ι.injective.eq_iff, map_one, map_prod]
  simp only [map_zpow₀]
  rw [← e.prod_comp]
  simp only [Equiv.symm_apply_apply, hz]

/-- Two entries with equal values keep equal values under a map with the
same relations. -/
theorem pair_rel {n : ℕ} (z w : Fin n → ℂ) (hz : ∀ i, z i ≠ 0) (hw : ∀ i, w i ≠ 0)
    (hsame : ∀ v, IsRelC w v ↔ IsRelC z v) (i j : Fin n) (h : z i = z j) : w i = w j := by
  classical
  by_cases hij : i = j
  · rw [hij]
  have single : ∀ (u : Fin n → ℂ) (k : Fin n), ∏ m, u m ^ (Pi.single k (1 : ℤ) : Fin n → ℤ) m = u k := by
    intro u k
    rw [Finset.prod_eq_single k (fun m _ hm => by simp [hm]) (by simp)]
    simp
  have key : ∀ u : Fin n → ℂ, (∀ m, u m ≠ 0) →
      (IsRelC u (Pi.single i 1 - Pi.single j 1) ↔ u i = u j) := by
    intro u hu
    unfold IsRelC
    simp only [Pi.sub_apply]
    rw [prod_zpow_sub _ _ hu, div_eq_one_iff_eq (prod_zpow_ne_zero _ hu), single, single]
  exact (key w hw).1 ((hsame _).2 ((key z hz).2 h))

/-- **The step of the specialization** at a valid certificate. -/
theorem out_step (c : SheetCode) (S : EdgeProblem) (hD : Denotes c S) (hzf : S.ZeroFree)
    (cert : Cert) (hv : valid c cert = true) :
    ∃ T : EdgeProblem, Denotes (out c cert) T ∧ T.rows = S.rows ∧ T.cols = S.cols ∧
      T.ZeroFree ∧ T.Specialized ∧ Transfers S T := by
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
  set w := spec z U V F
  have hsame : ∀ v, IsRelC w v ↔ IsRelC z v := hsame
  -- the entries of the output code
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
  cases S with
  | @ordinary q P =>
    set ι := P.field.complexEmbedding
    let a : Fin c.size → P.field.K := fun i => P.interaction.table (e.symm i).1 (e.symm i).2
    have hza : z = fun i => ι (a i) := by
      funext i
      obtain ⟨p, rfl⟩ := e.surjective i
      rw [hzS]
      simp [a, EdgeProblem.entry, ι]
    have hw : ∀ i, w i = ι (specK a U V F i) := fun i => by
      rw [map_specK]; simp only [w, hza]
    -- symmetry of the specialized table
    have hsymm : ∀ x y : Fin q, specK a U V F (e (x, y)) = specK a U V F (e (y, x)) := by
      intro x y
      apply ι.injective
      rw [← hw, ← hw]
      refine pair_rel z w hz hne hsame _ _ ?_
      rw [hzS (x, y), hzS (y, x)]
      exact congrArg ι (P.interaction.symmetric x y)
    let N : SymPlGH.GHStatement.SymmetricInteraction P.field.K _ :=
      ⟨fun x y => specK a U V F (e (x, y)), fun x y => hsymm x y⟩
    refine ⟨.ordinary { P with interaction := N }, ?_, rfl, rfl, ?_, ?_, ?_⟩
    · exact hden _ rfl rfl rfl fun x y => by
        show ι (specK a U V F (e (x, y))) = _
        rw [← hw]; rfl
    · intro x y
      show ι (specK a U V F (e (x, y))) ≠ 0
      rw [← hw]; exact hne _
    · intro x y
      show ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ ι (specK a U V F (e (x, y))) = φ * q
      rw [← hw]; exact hsplit _
    · have relP : ∀ v : Fin _ × Fin _ → ℤ, (∏ p, P.interaction.table p.1 p.2 ^ v p = 1 ↔
          IsRelC z (fun i => v (e.symm i))) := fun v =>
        rel_iff_of ι e (fun p => P.interaction.table p.1 p.2) z (fun p => by rw [hzS]; rfl) v
      have relN : ∀ v : Fin _ × Fin _ → ℤ, (∏ p, N.table p.1 p.2 ^ v p = 1 ↔
          IsRelC w (fun i => v (e.symm i))) := fun v =>
        rel_iff_of ι e (fun p => N.table p.1 p.2) w (fun p => by rw [hw]) v
      have hPne : ∀ p : Fin _ × Fin _, P.interaction.table p.1 p.2 ≠ 0 := fun p h =>
        hzf p.1 p.2 (by simp [EdgeProblem.entry, h])
      have hNne : ∀ p : Fin _ × Fin _, N.table p.1 p.2 ≠ 0 := fun p h => by
        apply hne (e p)
        rw [hw]
        show ι (N.table p.1 p.2) = 0
        rw [h, map_zero]
      exact specialization_transfers_both P N
        (izps_of_rel _ _ hPne hNne fun v hv => (relN v).2 ((hsame _).2 ((relP v).1 hv)))
        (izps_of_rel _ _ hNne hPne fun v hv => (relP v).2 ((hsame _).1 ((relN v).1 hv)))
  | sorted Fld B =>
    set ι := Fld.complexEmbedding
    let a : Fin c.size → Fld.K := fun i => B (e.symm i).1 (e.symm i).2
    have hza : z = fun i => ι (a i) := by
      funext i
      obtain ⟨p, rfl⟩ := e.surjective i
      rw [hzS]
      simp [a, EdgeProblem.entry, ι]
    have hw : ∀ i, w i = ι (specK a U V F i) := fun i => by
      rw [map_specK]; simp only [w, hza]
    let B' : Fin _ → Fin _ → Fld.K := fun x y => specK a U V F (e (x, y))
    refine ⟨.sorted Fld B', ?_, rfl, rfl, ?_, ?_, ?_⟩
    · exact hden _ rfl rfl rfl fun x y => by
        show ι (specK a U V F (e (x, y))) = _
        rw [← hw]; rfl
    · intro x y
      show ι (specK a U V F (e (x, y))) ≠ 0
      rw [← hw]; exact hne _
    · intro x y
      show ∃ (φ : ℂ) (q : ℚ), IsOfFinOrder φ ∧ 0 < q ∧ ι (specK a U V F (e (x, y))) = φ * q
      rw [← hw]; exact hsplit _
    · have relB : ∀ v : Fin _ → Fin _ → ℤ, (∏ x, ∏ y, B x y ^ v x y = 1 ↔
          IsRelC z (fun i => v (e.symm i).1 (e.symm i).2)) := fun v => by
        rw [← rel_iff_of ι e (fun p => B p.1 p.2) z (fun p => by rw [hzS]; rfl)
          (fun p => v p.1 p.2), Fintype.prod_prod_type]
        exact Iff.rfl
      have relB' : ∀ v : Fin _ → Fin _ → ℤ, (∏ x, ∏ y, B' x y ^ v x y = 1 ↔
          IsRelC w (fun i => v (e.symm i).1 (e.symm i).2)) := fun v => by
        rw [← rel_iff_of ι e (fun p => B' p.1 p.2) w (fun p => by rw [hw])
          (fun p => v p.1 p.2), Fintype.prod_prod_type]
      have hBne : ∀ x y, B x y ≠ 0 := fun x y h =>
        hzf x y (by simp [EdgeProblem.entry, h])
      have hB'ne : ∀ x y, B' x y ≠ 0 := fun x y h => by
        apply hne (e (x, y))
        rw [hw]
        show ι (B' x y) = 0
        rw [h, map_zero]
      exact sortedSpecialization_transfers_both Fld B B'
        (izps_symmetricBlock B B' hBne hB'ne fun v hv => (relB' v).2 ((hsame _).2 ((relB v).1 hv)))
        (izps_symmetricBlock B' B hB'ne hBne fun v hv => (relB v).2 ((hsame _).1 ((relB' v).1 hv)))

/-- A code denoting a zero-free edge passes the admissibility test. -/
theorem adm_of_denotes (c : SheetCode) (S : EdgeProblem) (hD : Denotes c S) (hzf : S.ZeroFree) :
    adm c = true := by
  obtain ⟨hord, hrows, hcols, L, hL, hent⟩ := hD
  rw [adm_iff]
  refine ⟨L, hL, fun i hi => ?_⟩
  have hsize : c.size = S.rows * S.cols := by rw [SheetCode.size, hrows, hcols]
  obtain ⟨p, hp⟩ := (idx S c hsize).surjective ⟨i, hi⟩
  have hc' : 0 < S.cols := Fin.pos p.2
  have hi' : i = p.2 + S.cols * p.1 := by rw [← idx_val S c hsize, hp]
  have h1 : ((p.2 : ℕ) + S.cols * p.1) / S.cols = p.1 := by
    rw [Nat.add_mul_div_left _ _ hc', Nat.div_eq_of_lt p.2.isLt, zero_add]
  have h2 : ((p.2 : ℕ) + S.cols * p.1) % S.cols = p.2 := by
    rw [Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt p.2.isLt]
  have hz : c.z i = c.entry p.1 p.2 := by
    rw [SheetCode.z, hi', hcols, h1, h2]
  rw [hz]
  obtain ⟨g, v⟩ := hent p.1 p.2
  exact ⟨g, by rw [← v]; exact hzf _ _⟩

end Spec

end SymPlGH.Decision.Run
