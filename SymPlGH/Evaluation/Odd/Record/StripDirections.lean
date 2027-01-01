module

public import SymPlGH.Evaluation.Odd.Record.VisibleClasses
public import SymPlGH.Evaluation.Odd.Record.Even.EvenProbeTables
public import SymPlGH.Evaluation.Odd.Record.ReducedFamily
public import SymPlGH.Evaluation.Odd.Record.Core.CoreNativeOf

/-!
# The representative index of a probe row and the total far lines

Lemmas 14.36 and 14.37 (the bank of representatives),
Lemma 14.37.

A probe row has a representative index in a bank of probe rows: the index of the representative of its line when it is
a nonzero multiple of a representative, the last index otherwise (`ProbeTables.dirOf`). In a reduced bank the index is
that of a representative exactly when the row is a nonzero multiple of it (`ProbeTables.dirOf_eq_castSucc_iff`).

The representative index of a family of rows is a congruence of its support (`ProbeTables.dirOf_congruence`, the
label of Lemma 14.36 with the congruence `E` of Lemma 12.7): when the rows are nonzero multiples of representatives
where they do not vanish, a relation preserved by the operation holds on the domain exactly where the row is nonzero
(the diagonal of the pair test), and a relation of pairs preserved by the operation holds exactly at the pairs of
parallel nonzero rows (the pair test).

A line letter whose selected piece at a slot meets every block on the left meets every block on the right: the map of
a right block to its left block is onto, hence defined everywhere (`MoritaLines.cols_of_rows`), so the partial bijection
of the letter at the slot is defined at every right block (`MoritaLines.leftOf_single_total`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.Core (LabelCongruence tupleTernaryOperation)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

namespace MoritaLines

variable (M : MoritaLines R laws)

/-- **A line letter meeting every block on the left meets every block on the right** (Lemma 14.37): choosing for every
left block a right block of positive multiplicity gives a map of the blocks into themselves that is one to one, the
left block of a right block being unique on a line; so it is onto. -/
theorem cols_of_rows {x : Fin R.letters} (hx : M.isLine x) (i : Fin (R.readerCount x))
    (hrow : ∀ b, ∃ c, 0 < M.mult x i b c) : ∀ c, ∃ b, 0 < M.mult x i b c := by
  choose g hg using hrow
  have hinj : Function.Injective g := by
    intro b b' h
    exact M.line_partial x hx i b b' (g b) (hg b) (by rw [h]; exact hg b')
  have hsurj : Function.Surjective g := Finite.injective_iff_surjective.mp hinj
  intro c
  obtain ⟨b, hb⟩ := hsurj c
  exact ⟨b, hb ▸ hg b⟩

/-- **The partial bijection of a line letter meeting every block on the left is defined at every right block.** -/
theorem leftOf_single_total {x : Fin R.letters} (hx : M.isLine x) (i : Fin (R.readerCount x))
    (hrow : ∀ b, ∃ c, 0 < M.mult x i b c) (c : Fin M.blocks) : ∃ b, M.leftOf [⟨x, i⟩] c = some b := by
  obtain ⟨b, hb⟩ := M.cols_of_rows hx i hrow c
  exact ⟨b, M.leftOf_single hx i hb⟩

end MoritaLines

namespace ProbeTables

variable {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  (P : ProbeTables M hsize Λ val)

open Classical in
/-- **The representative index of a probe row** (Lemmas 14.36 and 14.37): the index of a representative of which the
row is a nonzero multiple, the last index when there is none. -/
def dirOf (x : M.PRow) : Fin (P.n + 1) :=
  if h : ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x = μ • P.rep r then h.choose.castSucc else Fin.last _

/-- **In a reduced bank the representative index of a row is that of a representative exactly when the row is a
nonzero multiple of it.** -/
theorem dirOf_eq_castSucc_iff (hred : ReducedFamily L.K P.rep) (x : M.PRow) (r : Fin P.n) :
    P.dirOf x = r.castSucc ↔ ∃ μ : L.K, μ ≠ 0 ∧ x = μ • P.rep r := by
  classical
  unfold dirOf
  by_cases h : ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x = μ • P.rep r
  · rw [dite_eq_left h]
    obtain ⟨μ₀, hμ₀, hx₀⟩ := h.choose_spec
    constructor
    · intro e
      rw [← Fin.castSucc_injective _ e]
      exact ⟨μ₀, hμ₀, hx₀⟩
    · rintro ⟨μ, hμ, hx⟩
      congr 1
      refine hred _ _ (μ₀⁻¹ * μ) ?_
      have e : μ₀ • P.rep h.choose = μ • P.rep r := hx₀.symm.trans hx
      calc P.rep h.choose = μ₀⁻¹ • (μ₀ • P.rep h.choose) := by rw [smul_smul, inv_mul_cancel₀ hμ₀, one_smul]
        _ = μ₀⁻¹ • (μ • P.rep r) := by rw [e]
        _ = (μ₀⁻¹ * μ) • P.rep r := by rw [smul_smul]
  · rw [dite_eq_right h]
    constructor
    · intro e
      exact absurd e (Fin.castSucc_lt_last r).ne'
    · rintro ⟨μ, hμ, hx⟩
      exact absurd ⟨r, μ, hμ, hx⟩ h

/-- The representative index of a row is not the last index exactly when the row is a nonzero multiple of a
representative. -/
theorem dirOf_ne_last_iff (x : M.PRow) :
    P.dirOf x ≠ Fin.last _ ↔ ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x = μ • P.rep r := by
  classical
  unfold dirOf
  by_cases h : ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x = μ • P.rep r
  · rw [dite_eq_left h]
    exact ⟨fun _ => h, fun _ => (Fin.castSucc_lt_last _).ne⟩
  · rw [dite_eq_right h]
    exact ⟨fun e => absurd rfl e, fun e => absurd e h⟩

/-- **The representative index of a family of rows is a congruence of its support** (Lemma 14.36: the direction fibres
at `γ` are the fibres of the label sending `z` to the representative of `x_(v,γ)(z)`, with the congruence `E` of
Lemma 14.36): on
a domain where the nonzero rows are nonzero multiples of representatives of a reduced bank, when a relation `Δ`
preserved by the operation together with the domain holds exactly where the row is nonzero and a relation `E` of pairs
preserved by the operation holds at two nonzero rows exactly when they are parallel, the support of the index is
preserved and the index is a label congruence of it. -/
theorem dirOf_congruence (hred : ReducedFamily L.K P.rep) {q N : ℕ} (op : Fin q → Fin q → Fin q → Fin q)
    (D : (Fin N → Fin q) → Prop) (x : (Fin N → Fin q) → M.PRow)
    (hin : ∀ z, D z → x z ≠ 0 → ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x z = μ • P.rep r)
    (Δ : (Fin N → Fin q) → Prop) (hΔ : PreservesRelation op (fun z => D z ∧ Δ z))
    (hΔx : ∀ z, D z → (Δ z ↔ x z ≠ 0)) (E : (Fin N → Fin q) → (Fin N → Fin q) → Prop)
    (hE : ∀ a b c a' b' c', E a a' → E b b' → E c c' →
      E (tupleTernaryOperation op a b c) (tupleTernaryOperation op a' b' c'))
    (hEx : ∀ z z', D z → D z' → x z ≠ 0 → x z' ≠ 0 → (E z z' ↔ ∃ μ : L.K, μ ≠ 0 ∧ x z = μ • x z')) :
    PreservesRelation op (fun z => D z ∧ P.dirOf (x z) ≠ Fin.last _) ∧
      LabelCongruence op (fun z => D z ∧ P.dirOf (x z) ≠ Fin.last _) (fun z => P.dirOf (x z)) := by
  -- on the domain the index is defined exactly where the row is nonzero
  have hsupp : ∀ z, D z → (P.dirOf (x z) ≠ Fin.last _ ↔ x z ≠ 0) := by
    intro z hz
    rw [P.dirOf_ne_last_iff]
    constructor
    · rintro ⟨r, μ, hμ, hx⟩
      rw [hx]
      exact smul_ne_zero hμ (P.rep_ne r)
    · exact hin z hz
  have hS : PreservesRelation op (fun z => D z ∧ P.dirOf (x z) ≠ Fin.last _) := by
    intro z₁ z₂ z₃ h₁ h₂ h₃
    obtain ⟨d, hd⟩ := hΔ z₁ z₂ z₃ ⟨h₁.1, (hΔx z₁ h₁.1).mpr ((hsupp z₁ h₁.1).mp h₁.2)⟩
      ⟨h₂.1, (hΔx z₂ h₂.1).mpr ((hsupp z₂ h₂.1).mp h₂.2)⟩ ⟨h₃.1, (hΔx z₃ h₃.1).mpr ((hsupp z₃ h₃.1).mp h₃.2)⟩
    exact ⟨d, (hsupp _ d).mpr ((hΔx _ d).mp hd)⟩
  -- at a nonzero row the index is that of its representative
  have hidx : ∀ z, D z → x z ≠ 0 → ∃ (r : Fin P.n) (μ : L.K), μ ≠ 0 ∧ x z = μ • P.rep r ∧
      P.dirOf (x z) = r.castSucc := by
    intro z hz hx
    obtain ⟨r, μ, hμ, he⟩ := hin z hz hx
    exact ⟨r, μ, hμ, he, (P.dirOf_eq_castSucc_iff hred (x z) r).mpr ⟨μ, hμ, he⟩⟩
  refine ⟨hS, labelCongruence_of_pairs op _ _ (fun _ => ()) (fun _ => ()) E hS
    (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) (fun _ _ _ _ _ _ _ _ _ _ _ _ _ _ _ => rfl) hE ?_
    (fun _ _ _ _ _ => ⟨rfl, rfl⟩) ?_⟩
  · intro z z' hz hz' hl
    have hx := (hsupp z hz.1).mp hz.2
    have hx' := (hsupp z' hz'.1).mp hz'.2
    obtain ⟨r, μ, hμ, he, hr⟩ := hidx z hz.1 hx
    obtain ⟨r', μ', hμ', he', hr'⟩ := hidx z' hz'.1 hx'
    have hrr : r = r' := Fin.castSucc_injective _ (hr.symm.trans (hl.trans hr'))
    subst hrr
    refine (hEx z z' hz.1 hz'.1 hx hx').mpr ⟨μ * μ'⁻¹, mul_ne_zero hμ (inv_ne_zero hμ'), ?_⟩
    rw [he, he', smul_smul, mul_assoc, inv_mul_cancel₀ hμ', mul_one]
  · intro z z' hz hz' hE' _ _
    have hx := (hsupp z hz.1).mp hz.2
    have hx' := (hsupp z' hz'.1).mp hz'.2
    obtain ⟨ν, hν, hpar⟩ := (hEx z z' hz.1 hz'.1 hx hx').mp hE'
    obtain ⟨r', μ', hμ', he', hr'⟩ := hidx z' hz'.1 hx'
    have hz₀ : P.dirOf (x z) = r'.castSucc :=
      (P.dirOf_eq_castSucc_iff hred (x z) r').mpr ⟨ν * μ', mul_ne_zero hν hμ', by rw [hpar, he', smul_smul]⟩
    exact hz₀.trans hr'.symm

open Classical in
/-- **The label of the directions of a family of rows at the columns `ok`** (Lemma 14.36): the
representative index of the
row at a column of `ok`, the last index at the other columns. -/
def stripDir {N q : ℕ} (ok : Fin M.blocks → Prop) (x : Fin M.blocks → (Fin N → Fin q) → M.PRow) (col : Fin M.blocks)
    (z : Fin N → Fin q) : Fin (P.n + 1) :=
  if ok col then P.dirOf (x col z) else Fin.last _

/-- On an admissible block the strip direction is the direction of the entry. -/
theorem stripDir_of_ok {N q : ℕ} (ok : Fin M.blocks → Prop) (x : Fin M.blocks → (Fin N → Fin q) → M.PRow)
    {col : Fin M.blocks} (h : ok col) (z : Fin N → Fin q) : P.stripDir ok x col z = P.dirOf (x col z) := by
  classical
  unfold stripDir
  rw [ite_eq_left h]

/-- On an inadmissible block the strip direction is the last value. -/
theorem stripDir_of_not_ok {N q : ℕ} (ok : Fin M.blocks → Prop) (x : Fin M.blocks → (Fin N → Fin q) → M.PRow)
    {col : Fin M.blocks} (h : ¬ ok col) (z : Fin N → Fin q) : P.stripDir ok x col z = Fin.last _ := by
  classical
  unfold stripDir
  rw [ite_eq_right h]

end ProbeTables

end SymPlGH.Evaluation.Odd.Record
