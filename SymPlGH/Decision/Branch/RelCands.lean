module

public import SymPlGH.Decision.Branch.RelOrd
public import SymPlGH.Decision.Branch.OmegaIso
public import SymPlGH.Decision.Branch.RelSearch
public import SymPlGH.Decision.Bounded.Test

/-!
# The computed candidates of the reduction of Lemma 45.1

Lemma 45.1 and Theorem 45.2. With `N = omegaOrd c` and
`ω = exp(2πi/N)`, described by `omegaIsos N` after the numbers of `c` and a zero padding, the candidate
sorted code for `n` columns, a table `k` of exponents below `N` indexed by colours and columns and a
choice `T` of colours (`relCand`) has the entries `M(x, x) ω^{k(x, α)}` and the fraction
`ν = 1 / ∑_{x ∈ T} ω^{k(x, 0)}`. The candidates range over `n ≤ c.rows`, all tables and all choices
(`relCands`).

Completeness (`relCands_complete`): at FRT of an all-even ordinary sheet, every ratio of entries of
the regular block `Λ` is a power of `ω` (`exists_sortedSheet_ord`, `IsPrimitiveRoot`); with `k` the
exponents of `Λ(i(x), α) / Λ(a₀, α₀)` and `T` one colour per class, `ν = Λ(a₀, α₀) / √n` and the entries
are `μ β_x² Λ(i(x), α)` with `μ = s / Λ(a₀, α₀)`, so `relB_complete_core` applies.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Branch

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Arithmetic SymPlGH.Assembly
open SymPlGH.Hardness.Ordinary SymPlGH.Evaluation.Parity SymPlGH.ProjectingSpider
open PlanarCounting.Statement SymPlGH.GHStatement
open scoped BigOperators ComplexConjugate Matrix

/-! ### The candidates -/

/-- The description of `0`. -/
def zeroIso : Iso := ([0, 1], (-1, 1), (1, 1))

/-- The isolating code `zeroIso` describes the number zero. -/
theorem zeroIso_describes : Describes zeroIso 0 := by
  refine ⟨by simp [zeroIso, evalZ], ⟨by simp [zeroIso], by simp [zeroIso]⟩, fun z hz _ => ?_⟩
  simpa [zeroIso, evalZ] using hz

/-- The complex variable of `ω`: after the numbers of `c` and the variables used by its entries. -/
def omegaVar (c : SheetCode) : ℕ := c.vars.length + usedBound c

/-- The descriptions of a candidate: those of `c`, a zero padding, `Re ω`, `Im ω`. -/
def relVars (c : SheetCode) : List Iso :=
  c.vars ++ List.replicate (2 * omegaVar c - c.vars.length) zeroIso ++
    [(omegaIsos (omegaOrd c)).1, (omegaIsos (omegaOrd c)).2]

/-- The fraction `ω`. -/
def omegaNum (c : SheetCode) : NumC := NumC.ofCP (CP.var (omegaVar c))

/-- The exponent of a table at a colour and a column. -/
def kAt (k : List (List ℕ)) (x α : ℕ) : ℕ := (k.getD x []).getD α 0

/-- The entry `M(x, x) ω^{k(x, α)}`. -/
def relEntry (c : SheetCode) (k : List (List ℕ)) (x α : ℕ) : NumC :=
  NumC.mul (c.entry x x) (NumC.npow (omegaNum c) (kAt k x α))

/-- The fraction `1 / ∑_{x ∈ T} ω^{k(x, 0)}`. -/
def relNu (c : SheetCode) (k : List (List ℕ)) (T : List Bool) : NumC :=
  NumC.inv (sumR c.rows fun x => bif T.getD x false then NumC.npow (omegaNum c) (kAt k x 0) else NumC.ofInt 0)

/-- **The candidate sorted code** with `n` columns, exponent table `k` and choice `T`. -/
def relCand (c : SheetCode) (n : ℕ) (k : List (List ℕ)) (T : List Bool) : SheetCode × NumC :=
  ((false, (c.rows, n), relVars c,
      (List.range c.rows).map fun x => (List.range n).map fun α => relEntry c k x α),
    relNu c k T)

/-- All choices of one member from each list. -/
def sectionsL {α : Type} (L : List (List α)) : List (List α) :=
  L.foldr (fun l acc => acc.flatMap fun s => l.map (· :: s)) [[]]

/-- A list lies in `sectionsL L` exactly when its entries are members of the corresponding lists of
    `L`. -/
theorem mem_sectionsL {α : Type} : ∀ (L : List (List α)) (f : List α),
    f ∈ sectionsL L ↔ List.Forall₂ (· ∈ ·) f L
  | [], f => by simp [sectionsL]
  | l :: L, f => by
    show f ∈ (sectionsL L).flatMap (fun s => l.map (· :: s)) ↔ _
    rw [List.mem_flatMap]
    constructor
    · rintro ⟨s, hs, hf⟩
      obtain ⟨a, ha, rfl⟩ := List.mem_map.1 hf
      exact .cons ha ((mem_sectionsL L s).1 hs)
    · intro h
      cases h with
      | cons ha hs => exact ⟨_, (mem_sectionsL L _).2 hs, List.mem_map.2 ⟨_, ha, rfl⟩⟩

/-- All `r × n` tables with entries below `N`. -/
def relTables (r n N : ℕ) : List (List (List ℕ)) :=
  sectionsL (List.replicate r (sectionsL (List.replicate n (List.range N))))

/-- All Boolean lists of length `r`. -/
def relBools (r : ℕ) : List (List Bool) := sectionsL (List.replicate r [false, true])

/-- **The candidates of the reduction of Lemma 45.1.** -/
def relCands (c : SheetCode) : List (SheetCode × NumC) :=
  (List.range (c.rows + 1)).flatMap fun n => (relTables c.rows n (omegaOrd c)).flatMap fun k =>
    (relBools c.rows).map fun T => relCand c n k T

/-- A list is a section of `r` copies of `l` exactly when it has length `r` and all its entries lie
    in `l`. -/
theorem forall₂_mem_replicate {α : Type} {l : List α} {s : List α} (r : ℕ) :
    List.Forall₂ (· ∈ ·) s (List.replicate r l) ↔ s.length = r ∧ ∀ a ∈ s, a ∈ l := by
  induction r generalizing s with
  | zero => cases s <;> simp
  | succ r ih =>
    cases s with
    | nil => simp
    | cons a s =>
      rw [List.replicate_succ, List.forall₂_cons, ih]
      simp only [List.length_cons, List.mem_cons, forall_eq_or_imp]
      constructor
      · rintro ⟨h1, h2, h3⟩; exact ⟨by omega, h1, h3⟩
      · rintro ⟨h1, h2, h3⟩; exact ⟨h2, by omega, h3⟩

/-- Every candidate built from data of the right sizes lies in the computed candidate list of the
    code. -/
theorem mem_relCands {c : SheetCode} {n : ℕ} {k : List (List ℕ)} {T : List Bool} (hn : n ≤ c.rows)
    (hk : k.length = c.rows ∧ ∀ row ∈ k, row.length = n ∧ ∀ j ∈ row, j < omegaOrd c)
    (hT : T.length = c.rows) : relCand c n k T ∈ relCands c := by
  refine List.mem_flatMap.2 ⟨n, List.mem_range.2 (by omega), List.mem_flatMap.2 ⟨k, ?_, List.mem_map.2
    ⟨T, ?_, rfl⟩⟩⟩
  · rw [relTables, mem_sectionsL, forall₂_mem_replicate]
    refine ⟨hk.1, fun row hrow => ?_⟩
    rw [mem_sectionsL, forall₂_mem_replicate]
    exact ⟨(hk.2 row hrow).1, fun j hj => List.mem_range.2 ((hk.2 row hrow).2 j hj)⟩
  · rw [relBools, mem_sectionsL, forall₂_mem_replicate]
    exact ⟨hT, fun b _ => by cases b <;> simp⟩

/-! ### Completeness -/

/-- An isolating code that describes a number has a nonempty polynomial. -/
theorem describes_ne_nil {d : Iso} {x : ℝ} (h : Describes d x) : d.1 ≠ [] := by
  intro h0
  obtain ⟨-, ⟨h1, h2⟩, huniq⟩ := h
  set t : ℝ := (d.2.2.1 - d.2.2.2 * x) / (d.2.2.2 + 1) / 2 with ht
  have hden : (0 : ℝ) < d.2.2.2 + 1 := by positivity
  have htpos : 0 < t := by rw [ht]; positivity
  have hz := huniq (x + t) (by simp [evalZ, h0]) ⟨?_, ?_⟩
  · linarith
  · have : (0 : ℝ) ≤ d.2.1.2 := by positivity
    nlinarith
  · have e : (d.2.2.2 : ℝ) * t < (d.2.2.2 + 1) * t := by nlinarith
    have e2 : (d.2.2.2 + 1 : ℝ) * t = (d.2.2.1 - d.2.2.2 * x) / 2 := by
      rw [ht]; field_simp
    nlinarith

/-- Under a pointwise relation between two lists, every member of the first list is related to some
    element. -/
theorem forall₂_exists_left {α β : Type} {R : α → β → Prop} :
    ∀ {l₁ : List α} {l₂ : List β}, List.Forall₂ R l₁ l₂ → ∀ a ∈ l₁, ∃ b, R a b
  | _, _, .nil => fun _ h => by simp at h
  | _, _, .cons hab t => fun a ha => by
    rcases List.mem_cons.1 ha with rfl | ha
    · exact ⟨_, hab⟩
    · exact forall₂_exists_left t a ha

/-- The degree bound of a list of isolating descriptions is at least two. -/
theorem degBound_ge_two {ds : List Iso} {L : List ℝ} (h : List.Forall₂ Describes ds L) : 2 ≤ degBound ds := by
  have hpos : 0 < (ds.map fun d => d.1.length).prod := by
    apply List.prod_pos
    intro m hm
    obtain ⟨d, hd, rfl⟩ := List.mem_map.1 hm
    obtain ⟨x, hx⟩ := forall₂_exists_left h d hd
    exact List.length_pos_iff.2 (describes_ne_nil hx)
  unfold degBound
  omega

/-- For a code with at least two rows whose numbers are described, the order `omegaOrd c` is at
    least sixteen. -/
theorem omegaOrd_ge {c : SheetCode} {L : List ℝ} (hL : List.Forall₂ Describes c.vars L) (hr : 2 ≤ c.rows) :
    16 ≤ omegaOrd c := by
  have h2 := degBound_ge_two hL
  have hD : 8 ≤ degBound c.vars * c.rows ^ 2 := by nlinarith
  have hdvd := dvd_torsionExp (D := degBound c.vars * c.rows ^ 2) (k := 2 * (degBound c.vars * c.rows ^ 2))
    (by omega) le_rfl
  have := Nat.le_of_dvd (torsionExp_pos _) hdvd
  unfold omegaOrd
  omega

/-- A relation between `a` and `b` gives the relation between the lists of `m` copies of each. -/
theorem forall₂_replicate {α β : Type} {R : α → β → Prop} {a : α} {b : β} (h : R a b) :
    ∀ m, List.Forall₂ R (List.replicate m a) (List.replicate m b)
  | 0 => .nil
  | m + 1 => .cons h (forall₂_replicate h m)

/-- Summing over the rows the values at the class representatives recovers the sum over the classes
    of an ordinary lift. -/
theorem sum_rep_ite {q : ℕ} {D : Fin q → Fin q → ℂ} (L : OrdinaryLift D) (f : Fin L.order → ℂ) :
    ∑ x : Fin q, (if x = rep L (L.rowClass x) then f (L.rowClass x) else 0) = ∑ a, f a := by
  rw [Finset.sum_ite, Finset.sum_const_zero, add_zero]
  have himg : Finset.univ.filter (fun x : Fin q => x = rep L (L.rowClass x)) =
      Finset.univ.image (rep L) := by
    ext x
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
    constructor
    · intro h; exact ⟨_, h.symm⟩
    · rintro ⟨a, rfl⟩; rw [rep_spec]
  rw [himg, Finset.sum_image fun a _ b _ h => by rw [← rep_spec L a, ← rep_spec L b, h]]
  exact Finset.sum_congr rfl fun a _ => by rw [rep_spec]

variable {q : ℕ} {P : Presentation q} {c : SheetCode}

/-- **Completeness of the reduction of Lemma 45.1 on the computed candidates.** -/
theorem relCands_complete : SymPlGH.Decision.Bounded.RelCompleteB relCands := by
  intro c S hb hd hS hf
  obtain ⟨q, P, rfl⟩ := ordinary_of_even hb hd
  obtain ⟨h2, -⟩ := (branchOf_ordinary hd hS).2.1.1 hb
  set Lf := sheetLift P hS
  have hdiag : ∀ a, Lf.core a a = 1 := sheetLift_diag P hS
  obtain ⟨G, Λ, F, B, hΛ, hGu, hcol, -, tri, hunit, htor, hB, hSh, hord⟩ := exists_sortedSheet_ord hd hS hf h2
  have hΛ' : Λ = ((Real.sqrt Lf.order : ℝ) : ℂ) • G := hΛ
  set σ : ℂ := ((Real.sqrt Lf.order : ℝ) : ℂ)
  have hσ : σ ≠ 0 := by
    have : (0 : ℝ) < Real.sqrt Lf.order := Real.sqrt_pos.2 (by exact_mod_cast Lf.order_pos)
    exact Complex.ofReal_ne_zero.2 this.ne'
  set s := Lf.scale
  have hs0 : s ≠ 0 := Lf.scale_ne_zero
  have hd' := hd
  obtain ⟨-, hrows, -, L, hL, hent⟩ := hd'
  change c.rows = q at hrows
  have hq0 : 0 < q := Lf.toPeriodicLift.rows_pos
  have hnq : Lf.order ≤ q := by
    simpa using Fintype.card_le_of_surjective Lf.rowClass fun a => exists_row Lf.toPeriodicLift a
  set N := omegaOrd c
  have hN : 16 ≤ N := omegaOrd_ge hL (by rw [hrows]; omega)
  -- ω and the exponents
  set ω : ℂ := Complex.exp (2 * Real.pi * Complex.I / N)
  have hprim : IsPrimitiveRoot ω N := Complex.isPrimitiveRoot_exp N (by omega)
  set a₀ := Lf.rowClass ⟨0, hq0⟩
  set α₀ : Fin Lf.order := ⟨0, Lf.order_pos⟩
  have hΛne : ∀ a α, Λ a α ≠ 0 := fun a α h0 => by
    have := hunit a α; rw [h0, zero_mul] at this; exact zero_ne_one this
  have : NeZero N := ⟨by omega⟩
  have hk : ∀ a α, ∃ j < N, ω ^ j = Λ a α / Λ a₀ α₀ := fun a α =>
    hprim.eq_pow_of_pow_eq_one (hord a α a₀ α₀)
  choose kf hkfN hkf using hk
  set kList : List (List ℕ) := (List.range q).map fun x => (List.range Lf.order).map fun α =>
    if h : x < q ∧ α < Lf.order then kf (Lf.rowClass ⟨x, h.1⟩) ⟨α, h.2⟩ else 0
  have hkAt : ∀ (x : Fin q) (α : Fin Lf.order), kAt kList x α = kf (Lf.rowClass x) α := by
    intro x α
    simp [kAt, kList, List.getD_eq_getElem?_getD, x.isLt, α.isLt]
  set TList : List Bool := (List.range q).map fun x =>
    if h : x < q then decide ((⟨x, h⟩ : Fin q) = rep Lf (Lf.rowClass ⟨x, h⟩)) else false
  have hT : ∀ x : Fin q, TList.getD x false = decide (x = rep Lf (Lf.rowClass x)) := by
    intro x
    simp [TList, List.getD_eq_getElem?_getD, x.isLt]
  -- the numbers of the candidate
  set K₀ := omegaVar c
  set len := c.vars.length
  have hlen : L.length = len := (List.Forall₂.length_eq hL).symm
  have hK : K₀ = len + usedBound c := rfl
  have hlenK : len ≤ 2 * K₀ := by omega
  set Lx : List ℝ := List.replicate (2 * K₀ - len) 0 ++ [Real.cos (2 * Real.pi / N), Real.sin (2 * Real.pi / N)]
  have hpre' : (L ++ List.replicate (2 * K₀ - len) (0 : ℝ)).length = 2 * K₀ := by simp [hlen]; omega
  have hcos : envOf (L ++ Lx) (2 * K₀) = Real.cos (2 * Real.pi / N) := by
    simp only [envOf, Lx]
    rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_right (by rw [hpre'])]
    simp [hpre']
  have hsin : envOf (L ++ Lx) (2 * K₀ + 1) = Real.sin (2 * Real.pi / N) := by
    simp only [envOf, Lx]
    rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_right (by rw [hpre']; omega)]
    simp [hpre']
  have hω : NumC.val (envOf (L ++ Lx)) (omegaNum c) = ω := by
    rw [omegaNum, NumC.val_ofCP, CP.eval_var]
    have e : ω = Complex.exp (((2 * Real.pi / N : ℝ) : ℂ) * Complex.I) := by
      simp only [ω]; congr 1; push_cast; ring
    apply Complex.ext
    · simp only [CP.unknown]; rw [hcos, e, Complex.exp_ofReal_mul_I_re]
    · simp only [CP.unknown]; rw [hsin, e, Complex.exp_ofReal_mul_I_im]
  have hpad : ∀ a ∈ padAtoms c, Atom.Holds (envOf (L ++ Lx)) a := by
    intro a ha
    obtain ⟨j, hj, rfl⟩ := List.mem_map.1 ha
    obtain ⟨hj1, hj2⟩ := List.mem_filter.1 hj
    have hj1 := List.mem_range.1 hj1
    have hj2 : len ≤ j := by simpa using hj2
    rw [holds_zeroC, MPoly.eval_var]
    simp only [envOf, Lx]
    rw [← List.append_assoc, List.getD_eq_getElem _ _ (by simp [hlen]; omega),
      List.getElem_append_left (by rw [hpre']; omega),
      List.getElem_append_right (by rw [hlen]; omega)]
    simp
  -- the candidate
  set p := relCand c Lf.order kList TList
  have hc'ent : ∀ (x : Fin q) (α : Fin Lf.order), p.1.entry x α = relEntry c kList x α := by
    intro x α
    simp [p, relCand, SheetCode.entry, List.getD_eq_getElem?_getD, hrows, x.isLt, α.isLt]
  have vM : ∀ x x' : Fin q, NumC.Good (envOf (L ++ Lx)) (c.entry x x') ∧
      NumC.val (envOf (L ++ Lx)) (c.entry x x') = ordD P x x' := by
    intro x x'
    have hcols : c.cols = q := hd.2.2.1
    have e := entry_congr c hlen hpad (x := x) (y := x') (hrows ▸ x.isLt) (hcols ▸ x'.isLt)
    exact ⟨e.2.2 (hent x x').1, e.1.trans (hent x x').2.symm⟩
  have hMxx : ∀ x : Fin q, ordD P x x = s * Lf.rowPhase x ^ 2 := fun x => diag_entry hdiag x
  set Λ₀ := Λ a₀ α₀
  have hΛ₀ : Λ₀ ≠ 0 := hΛne a₀ α₀
  set μ : ℂ := s / Λ₀
  have hμ : μ ≠ 0 := div_ne_zero hs0 hΛ₀
  have hent' : ∀ (x : Fin q) (α : Fin Lf.order), NumC.Good (envOf (L ++ Lx)) (p.1.entry x α) ∧
      NumC.val (envOf (L ++ Lx)) (p.1.entry x α) = μ * F.complexEmbedding (B x α) := by
    intro x α
    rw [hc'ent]
    refine ⟨NumC.good_mul _ (vM x x).1 (NumC.good_npow _ (NumC.good_ofCP _ _) _), ?_⟩
    rw [relEntry, NumC.val_mul, NumC.val_npow, (vM x x).2, hω, hkAt, hkf, hB, hMxx]
    simp only [μ]
    field_simp
    rfl
  -- the fraction
  have hsum : ∀ i < c.rows, NumC.Good (envOf (L ++ Lx))
      (bif TList.getD i false then NumC.npow (omegaNum c) (kAt kList i 0) else NumC.ofInt 0) := by
    intro i _
    cases TList.getD i false
    · exact NumC.good_ofInt _ _
    · exact NumC.good_npow _ (NumC.good_ofCP _ _) _
  obtain ⟨gS, vS⟩ := sumR_spec (envOf (L ++ Lx)) c.rows _ hsum
  have hval : NumC.val (envOf (L ++ Lx)) (sumR c.rows fun x =>
      bif TList.getD x false then NumC.npow (omegaNum c) (kAt kList x 0) else NumC.ofInt 0) = σ / Λ₀ := by
    rw [vS, sum_fin_cast hrows (fun i => NumC.val (envOf (L ++ Lx))
      (bif TList.getD i false then NumC.npow (omegaNum c) (kAt kList i 0) else NumC.ofInt 0))]
    have e1 : ∀ x : Fin q, NumC.val (envOf (L ++ Lx))
        (bif TList.getD x false then NumC.npow (omegaNum c) (kAt kList x 0) else NumC.ofInt 0) =
        if x = rep Lf (Lf.rowClass x) then Λ (Lf.rowClass x) α₀ / Λ₀ else 0 := by
      intro x
      rw [hT x]
      by_cases hx : x = rep Lf (Lf.rowClass x)
      · rw [show decide (x = rep Lf (Lf.rowClass x)) = true from decide_eq_true hx, Bool.cond_true,
          SymPlGH.Decision.Compile.Bal.ite_of hx, NumC.val_npow, hω, show (0 : ℕ) = (α₀ : ℕ) from rfl, hkAt, hkf]
      · rw [show decide (x = rep Lf (Lf.rowClass x)) = false from decide_eq_false hx, Bool.cond_false,
          SymPlGH.Decision.Compile.Bal.ite_of_not hx]
        simp [NumC.val_ofInt]
    rw [Finset.sum_congr rfl fun x _ => e1 x, sum_rep_ite Lf (fun a => Λ a α₀ / Λ₀),
      ← Finset.sum_div]
    congr 1
    rw [hΛ']
    simp only [Matrix.smul_apply, smul_eq_mul, ← Finset.mul_sum]
    rw [hcol α₀, mul_one]
  have hσΛ : σ / Λ₀ ≠ 0 := div_ne_zero hσ hΛ₀
  have hνg : NumC.Good (envOf (L ++ Lx)) p.2 := NumC.good_inv _ (by rw [hval]; exact hσΛ)
  have hνv : NumC.val (envOf (L ++ Lx)) p.2 = μ⁻¹ * (s / σ) := by
    simp only [p, relCand, relNu]
    rw [NumC.val_inv, hval]
    simp only [μ]
    field_simp
  -- algebraicity of μ
  have hμa : IsAlgebraic ℚ μ := by
    have hβ0 : ∀ x : Fin q, IsAlgebraic ℚ (Lf.rowPhase x) := fun x =>
      isAlgebraic_of_torsion (Lf.rowPhase_torsion x)
    have hβne : ∀ x : Fin q, Lf.rowPhase x ≠ 0 := fun x => rowPhase_ne Lf.toPeriodicLift x
    have hMa : ∀ x : Fin q, IsAlgebraic ℚ (ordD P x x) := fun x =>
      ExactFieldPresentation.isAlgebraic_complexEmbedding P.field _
    have hsa : IsAlgebraic ℚ s := by
      have e : s = ordD P ⟨0, hq0⟩ ⟨0, hq0⟩ / Lf.rowPhase ⟨0, hq0⟩ ^ 2 := by
        rw [hMxx]; field_simp [hβne]
      rw [e, ← mem_algC]
      exact div_mem (mem_algC.2 (hMa _)) (pow_mem (mem_algC.2 (hβ0 _)) 2)
    have hΛa : IsAlgebraic ℚ Λ₀ := by
      have e : Λ₀ = F.complexEmbedding (B ⟨0, hq0⟩ α₀) / Lf.rowPhase ⟨0, hq0⟩ ^ 2 := by
        rw [hB]; field_simp [hβne]; rw [mul_comm]
      rw [e, ← mem_algC]
      exact div_mem (mem_algC.2 (ExactFieldPresentation.isAlgebraic_complexEmbedding F _))
        (pow_mem (mem_algC.2 (hβ0 _)) 2)
    rw [← mem_algC]
    exact div_mem (mem_algC.2 hsa) (mem_algC.2 hΛa)
  -- the descriptions
  have hL' : List.Forall₂ Describes (relVars c) (L ++ Lx) := by
    rw [relVars, List.append_assoc]
    refine List.rel_append hL (List.rel_append (forall₂_replicate zeroIso_describes _) ?_)
    have hdesc := omegaIsos_describe hN
    exact .cons hdesc.1 (.cons hdesc.2 .nil)
  have hpre : (relVars c).take c.vars.length = c.vars := by
    rw [relVars, List.append_assoc]; exact List.take_left
  obtain ⟨hrel, S', hS'⟩ := relB_complete_core hd hS hf h2 hL (fun x y => hent x y) hΛ' hGu hcol tri
    hunit htor hB hSh hμ hμa (c' := p.1) (ν := p.2) (Lx := Lx) rfl (by simp only [p, relCand, hrows]; rfl) rfl hpre hL'
    hpad hent' hνg hνv
  refine ⟨p, mem_relCands (by rw [hrows]; exact hnq) ⟨?_, ?_⟩ (by simp [TList, hrows]), hrel, rfl, S', hS'⟩
  · simp [kList, hrows]
  · intro row hrow
    simp only [kList, List.mem_map, List.mem_range] at hrow
    obtain ⟨x, hx, rfl⟩ := hrow
    refine ⟨by simp, fun j hj => ?_⟩
    simp only [List.mem_map, List.mem_range] at hj
    obtain ⟨α, hα, rfl⟩ := hj
    split_ifs
    · exact hkfN _ _
    · omega

end SymPlGH.Decision.Branch
