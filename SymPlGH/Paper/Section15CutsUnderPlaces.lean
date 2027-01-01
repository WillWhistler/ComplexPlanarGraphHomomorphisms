module

public import SymPlGH.Paper.Section15CutsUnderEnds

/-!
# Lemma 15.74 ((T1) cuts go to cuts) under a place

The generic form of (T1) for a family of pieces on any number of letters (`cuts_below_transport`), and the passage to
the pieces cut by a place `c`, a central projection of `𝒞` passing the pieces: the realisable projections under `c`
are the products `c y` of `c` with realisable `y` (`underPlace`), and the end projections of a cut piece `c Y` are the
end projections of `Y` cut by `c` (`pieceSupports_underPlace`).

Paper: Lemma 15.74.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section15Steps

open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Odd.Record.RecordDatum
  SymPlGH.Evaluation.Odd.Record.RecordDatum.WholeLifts
open SymPlGH.Paper.Section15 (PieceSupports)
open PlanarCounting.Statement (ExactFieldPresentation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} {W : R.WholeLifts laws}
  {p : ℕ} {base : Fin p → Fin R.letters} {rd : R.PieceReaders base}

/-- **(T1) for every cut below a minimal realisable projection**, for pieces on any number of letters: with lawful
charts, every live cut reaching a cut, the end projections among the realisable projections and the realisable
projections in `𝒞`, along a string running from a minimal realisable `k₀` to `k`, every cut `e ≤ k₀` has exactly one
cut `ẽ ≤ k` with `e T₁ = T₁ ẽ ≠ 0`, and `e ↦ ẽ` is a bijection from the cuts below `k₀` onto the cuts below `k`. -/
theorem cuts_below_transport {Ch : W.LocalCharts rd} (hCh : Ch.Laws) (hW : W.Laws) (snake : R.Snake)
    (hR : W.ReaderLaws rd) (hrd : ∀ a, R.OBimod laws (rd a)) (hri : ∀ a, ocomp laws (rd a) (rd a) = rd a)
    (hra : ∀ a, oadj laws (rd a) = rd a)
    (hreach : ∀ (a : Fin p) (e : W.Atom), ocut R e.1 (rd a) ≠ 0 → W.reach rd a e ≠ none)
    {Av : (R.Reg → L.K) → Prop} (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) (hAvS : ∀ z, Av z → W.Scalar z)
    {Q' Q : Fin p → R.Reg → L.K} (hS : ∀ a, PieceSupports laws Av (rd a) (Q' a) (Q a))
    {k₀ k : R.Reg → L.K} (hk₀ : R.MinimalAvail Av k₀) {U : List (Fin p)}
    (hU : PieceStringRuns laws Av rd k₀ U k) :
    (∀ e : W.Atom, R.prod k₀ e.1 = e.1 →
      ∃! e' : W.Atom, R.prod k e'.1 = e'.1 ∧
        ocut R e.1 (readerWord laws rd U) = rcut laws e'.1 (readerWord laws rd U) ∧
        rcut laws e'.1 (readerWord laws rd U) ≠ 0) ∧
    ∃ φ : {e : W.Atom // R.prod k₀ e.1 = e.1} ≃ {e' : W.Atom // R.prod k e'.1 = e'.1},
      ∀ e, ocut R e.1.1 (readerWord laws rd U) = rcut laws (φ e).1.1 (readerWord laws rd U) ∧
        rcut laws (φ e).1.1 (readerWord laws rd U) ≠ 0 := by
  have hex : ∀ e : W.Atom, R.prod k₀ e.1 = e.1 →
      ∃! e' : W.Atom, R.prod k e'.1 = e'.1 ∧
        ocut R e.1 (readerWord laws rd U) = rcut laws e'.1 (readerWord laws rd U) ∧
        rcut laws e'.1 (readerWord laws rd U) ≠ 0 := by
    intro e he
    obtain ⟨e', ht, he'⟩ := trm_of_runsFrom hAv hmul hAvS hS hreach U k₀ hk₀ hU e he
    have heq := W.trm_some rd e U e' ht
    have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra e U e' ht
    refine ⟨e', ⟨he', heq, heq ▸ hne⟩, fun e'' ⟨_, heq'', hne''⟩ => ?_⟩
    exact eq_of_rcut_eq hne'' (heq''.symm.trans heq)
  refine ⟨hex, ?_⟩
  let f : {e : W.Atom // R.prod k₀ e.1 = e.1} → {e' : W.Atom // R.prod k e'.1 = e'.1} :=
    fun e => ⟨(hex e.1 e.2).exists.choose, (hex e.1 e.2).exists.choose_spec.1⟩
  have hf : ∀ e, ocut R e.1.1 (readerWord laws rd U) = rcut laws (f e).1.1 (readerWord laws rd U) ∧
      rcut laws (f e).1.1 (readerWord laws rd U) ≠ 0 := fun e => (hex e.1 e.2).exists.choose_spec.2
  have hbij : Function.Bijective f := by
    refine ⟨fun e₁ e₂ h12 => ?_, fun e' => ?_⟩
    · have h1 := hf e₁
      have h2 := hf e₂
      rw [h12] at h1
      exact Subtype.ext (eq_of_ocut_eq (h1.1 ▸ h1.2) (h1.1.trans h2.1.symm))
    · obtain ⟨e, he, ht⟩ := trm_reached_of_runsFrom hAv hmul hAvS hS hW hreach U k₀ hk₀ hU e'.1 e'.2
      have heq := W.trm_some rd e U e'.1 ht
      have hne := ocut_readerWord_ne_zero_of_trm hCh hW snake hR hrd hri hra e U e'.1 ht
      refine ⟨⟨e, he⟩, Subtype.ext ?_⟩
      exact (hex e he).unique (hex e he).exists.choose_spec ⟨e'.2, heq, heq ▸ hne⟩
  exact ⟨Equiv.ofBijective f hbij, hf⟩

/-! ### Under a place -/

variable (R) in
/-- **The realisable projections under a place `c`**: the products `c y` with `y` realisable. -/
def underPlace (Av : (R.Reg → L.K) → Prop) (c : R.Reg → L.K) : (R.Reg → L.K) → Prop :=
  fun z => ∃ y, Av y ∧ z = R.prod c y

section Place

/-- `(c x) (c y) = c (x y)` for central `c`, `x` with `c c = c`. -/
theorem prod_place_mul (laws : R.Laws) {c x : R.Reg → L.K} (hcc : R.prod c c = c) (hx : R.IsCentral x)
    (y : R.Reg → L.K) : R.prod (R.prod c x) (R.prod c y) = R.prod c (R.prod x y) := by
  have h1 : R.prod x (R.prod c y) = R.prod c (R.prod x y) := by
    rw [← R.prod_assoc laws, R.prod_comm_of_central hx c, R.prod_assoc laws]
  rw [R.prod_assoc laws, h1, ← R.prod_assoc laws, hcc]

/-- Below `c s`: `y (c s) = y` gives `y c = y` and `y s = y`. -/
theorem le_of_le_place (laws : R.Laws) {c s y : R.Reg → L.K} (hcc : R.prod c c = c) (hs : R.IsCentral s)
    (hss : R.prod s s = s) (hy : R.prod y (R.prod c s) = y) : R.prod y c = y ∧ R.prod y s = y := by
  have hcs_c : R.prod (R.prod c s) c = R.prod c s := by
    rw [R.prod_assoc laws, R.prod_comm_of_central hs c, ← R.prod_assoc laws, hcc]
  have hcs_s : R.prod (R.prod c s) s = R.prod c s := by rw [R.prod_assoc laws, hss]
  constructor
  · rw [← hy, R.prod_assoc laws, hcs_c]
  · rw [← hy, R.prod_assoc laws, hcs_s]

variable {Av : (R.Reg → L.K) → Prop} {c : R.Reg → L.K}

theorem underPlace_centralIdem (laws : R.Laws) (hc : R.IsCentral c) (hcc : R.prod c c = c)
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) :
    ∀ z, underPlace R Av c z → R.IsCentral z ∧ R.prod z z = z := by
  rintro z ⟨y, hy, rfl⟩
  obtain ⟨hyc, hyy⟩ := hAv y hy
  exact ⟨R.isCentral_prod laws hc hyc, by rw [prod_place_mul laws hcc hyc, hyy]⟩

theorem underPlace_mul (laws : R.Laws) (hcc : R.prod c c = c)
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z)
    (hmul : ∀ x y, Av x → Av y → Av (R.prod x y)) :
    ∀ x y, underPlace R Av c x → underPlace R Av c y → underPlace R Av c (R.prod x y) := by
  rintro x y ⟨x', hx', rfl⟩ ⟨y', hy', rfl⟩
  exact ⟨R.prod x' y', hmul _ _ hx' hy', prod_place_mul laws hcc (hAv x' hx').1 y'⟩

theorem underPlace_scalar (hcS : W.Scalar c) (hAvS : ∀ z, Av z → W.Scalar z) :
    ∀ z, underPlace R Av c z → W.Scalar z := by
  rintro z ⟨y, hy, rfl⟩
  exact scalar_prod W hcS (hAvS y hy)

/-- **The end projections of a piece cut by a place passing it** are its end projections cut by the place. -/
theorem pieceSupports_underPlace (hc : R.IsCentral c) (hcc : R.prod c c = c)
    (hAv : ∀ z, Av z → R.IsCentral z ∧ R.prod z z = z) {b : Fin R.letters}
    {Θ : R.OMap [b] [b]} (hpass : ocut R c Θ = rcut laws c Θ) {sp' sp : R.Reg → L.K}
    (hS : PieceSupports laws Av Θ sp' sp) :
    PieceSupports laws (underPlace R Av c) (ocut R c Θ) (R.prod c sp') (R.prod c sp) := by
  obtain ⟨hsc', hss'⟩ := hAv sp' hS.left_avail
  obtain ⟨hsc, hss⟩ := hAv sp hS.right_avail
  have hcc' : R.prod (R.prod c sp') c = R.prod c sp' := by
    rw [R.prod_assoc laws, R.prod_comm_of_central hsc' c, ← R.prod_assoc laws, hcc]
  refine ⟨⟨sp', hS.left_avail, rfl⟩, ?_, fun y hy hyy hyle h0 => ?_, ⟨sp, hS.right_avail, rfl⟩, ?_,
    fun y hy hyy hyle h0 => ?_⟩
  · rw [ocut_ocut laws, hcc', ← ocut_ocut laws, hS.left_fix]
  · obtain ⟨hyc, hys⟩ := le_of_le_place laws hcc hsc' hss' hyle
    refine hS.left_faithful y hy hyy hys ?_
    rw [ocut_ocut laws, hyc] at h0
    exact h0
  · have e1 : rcut laws (R.prod c sp) Θ = ocut R c Θ := by
      rw [← rcut_rcut hc hsc, ← hpass, rcut_ocut laws hc, hS.right_fix]
    rw [rcut_ocut laws hc, e1, ocut_ocut laws, hcc]
  · obtain ⟨hyc, hys⟩ := le_of_le_place laws hcc hsc hss hyle
    refine hS.right_faithful y hy hyy hys ?_
    rw [hpass, rcut_rcut hc hy, R.prod_comm_of_central hc, hyc] at h0
    exact h0

end Place

/-- **The end projections are carried along an equation of bases and readers.** -/
theorem pieceSupports_congr {Av : (R.Reg → L.K) → Prop} {base₁ base₂ : Fin p → Fin R.letters} (hb : base₁ = base₂)
    {rd₁ : R.PieceReaders base₁} {rd₂ : R.PieceReaders base₂} (hrd : HEq rd₁ rd₂) {Q' Q : Fin p → R.Reg → L.K}
    (hS : ∀ a, PieceSupports laws Av (rd₁ a) (Q' a) (Q a)) : ∀ a, PieceSupports laws Av (rd₂ a) (Q' a) (Q a) := by
  subst hb
  cases eq_of_heq hrd
  exact hS

end SymPlGH.Paper.Section15Steps
