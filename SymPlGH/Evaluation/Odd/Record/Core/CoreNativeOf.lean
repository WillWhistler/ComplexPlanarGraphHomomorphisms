module

public import SymPlGH.Evaluation.Odd.Record.Core.CoreSupportClosed
public import SymPlGH.Evaluation.Odd.Record.ReducedFamily

/-!
# The label of the directions of a core is a congruence of its support

Lemma 14.36 (the direction fibres are the fibres of the label sending `z` to the
representative of `x_(v,γ)(z)`, with the congruence `E` of Section 14), Section 14,
Lemma 14.37 (one representative of every line), Section 12.

* `labelCongruence_of_pairs`: **a label of a support is a congruence when it is the kernel of a relation of pairs
  preserved by the operation, on the slices of two congruences**. The relation holds at pairs of equal labels; on a
  slice of the two congruences it gives equal labels; the support is preserved.
* `dirLabel_congruence`: **the label of the directions of a visit at a column is a congruence of its support**
  (`CoreNative.congruent`). The pair test `E` is preserved on pairs. On a slice of the top label and the twist, `E`
  holds exactly at the pairs whose rows are parallel, and the entries represent the rows. The bank has one
  representative of every line (Lemma 14.37), so parallel rows have one representative.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open SymPlGH.Core (LabelCongruence tupleTernaryOperation)

/-- **A label of a support is a congruence when it is the kernel of a relation of pairs preserved by the operation, on
the slices of two congruences** (Lemma 14.36 with the congruence `E` of Lemma 12.7). -/
theorem labelCongruence_of_pairs {D : Type*} {N : ℕ} {Q Q₁ Q₂ : Type*} (op : D → D → D → D)
    (S : (Fin N → D) → Prop) (lab : (Fin N → D) → Q) (t₁ : (Fin N → D) → Q₁) (t₂ : (Fin N → D) → Q₂)
    (E : (Fin N → D) → (Fin N → D) → Prop) (hS : PreservesRelation op S)
    (h₁ : LabelCongruence op S t₁) (h₂ : LabelCongruence op S t₂)
    (hE : ∀ a b c a' b' c', E a a' → E b b' → E c c' →
      E (tupleTernaryOperation op a b c) (tupleTernaryOperation op a' b' c'))
    (hlabE : ∀ z z', S z → S z' → lab z = lab z' → E z z')
    (hlabt : ∀ z z', S z → S z' → lab z = lab z' → t₁ z = t₁ z' ∧ t₂ z = t₂ z')
    (hElab : ∀ z z', S z → S z' → E z z' → t₁ z = t₁ z' → t₂ z = t₂ z' → lab z = lab z') :
    LabelCongruence op S lab := by
  intro a b c a' b' c' ha hb hc ha' hb' hc' e₁ e₂ e₃
  obtain ⟨ta, ta'⟩ := hlabt a a' ha ha' e₁
  obtain ⟨tb, tb'⟩ := hlabt b b' hb hb' e₂
  obtain ⟨tc, tc'⟩ := hlabt c c' hc hc' e₃
  exact hElab _ _ (hS a b c ha hb hc) (hS a' b' c' ha' hb' hc')
    (hE a b c a' b' c' (hlabE a a' ha ha' e₁) (hlabE b b' hb hb' e₂) (hlabE c c' hc hc' e₃))
    (h₁ a b c a' b' c' ha hb hc ha' hb' hc' ta tb tc) (h₂ a b c a' b' c' ha hb hc ha' hb' hc' ta' tb' tc')

/-- **An entry representing a probe row is a ledger times a representative exactly when the row is nonzero.** -/
theorem ProbeTables.represents_some_iff {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
    {val : Λ →* L.Kˣ} (P : ProbeTables M hsize Λ val) {x : P.Entry} {v : M.PRow} (h : P.Represents x v) :
    (∃ g r, x = some (some (g, r))) ↔ v ≠ 0 := by
  obtain ⟨hn, hv⟩ := h
  constructor
  · rintro ⟨g, r, rfl⟩
    rw [← hv]
    exact smul_ne_zero (Units.ne_zero _) (P.rep_ne r)
  · intro hx
    rcases x with _ | _ | ⟨g, r⟩
    · exact absurd rfl hn
    · exact absurd hv.symm hx
    · exact ⟨g, r, rfl⟩

/-- **An entry representing a full row is a ledger times a representative exactly when the row is nonzero.** -/
theorem EvenTables.represents_some_iff {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
    {laws : R.Laws} {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ]
    {val : Λ →* L.Kˣ} (T : EvenTables M hsize Λ val) {x : T.Entry} {v : M.FullRow} (h : T.Represents x v) :
    (∃ g r, x = some (some (g, r))) ↔ v ≠ 0 := by
  obtain ⟨hn, hv⟩ := h
  constructor
  · rintro ⟨g, r, rfl⟩
    rw [← hv]
    exact smul_ne_zero (Units.ne_zero _) (T.rep_ne r)
  · intro hx
    rcases x with _ | _ | ⟨g, r⟩
    · exact absurd rfl hn
    · exact absurd hv.symm hx
    · exact ⟨g, r, rfl⟩

section Native

variable {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}
  {M : MoritaLines R laws} {hsize : ∀ b, 0 < M.size b} {Λ : Type} [CommGroup Λ] {val : Λ →* L.Kˣ}
  {n : ℕ} {S : CouponSignature n} {H : Type} [Group H] {readers : Fin n → ℕ} {d : ℕ}
  {mv : R.Perms → H → List (Σ a : Fin n, Fin (readers a)) → List (Σ a : Fin n, Fin (readers a))} {N q : ℕ}
  (Wk : CoreWalk R S H d mv (Fin N → Fin q)) (Ev : CoreEval Wk M hsize Λ val)
  (ok : H → Fin M.blocks → Prop) (D : (Fin N → Fin q) → Prop)

/-- On the support the label of the directions is the code of the representative, the top label and the twist. -/
theorem dirLabel_of_entry (v : CoreVisit.Of Wk) (col : Fin M.blocks) (z : Fin N → Fin q) {g : Λ}
    {r : Fin Ev.P.n} (hg : CoreVisit.entryOf Wk Ev v z col = some (some (g, r))) :
    dirLabel Wk Ev v col z = (coreDirCode Ev.P (r, CoreVisit.topOf Wk v z, v.tw z)).castSucc := by
  unfold dirLabel
  rw [hg]

/-- **The label of the directions of a visit at a column is a congruence of its support** (Lemma 14.36, Section 14,
Lemma 14.37; `CoreNative.congruent`): when the support is preserved, the top label and the twist are congruences of the
support, the entries represent rows `x`, the bank has one representative of every line, and a relation `E` of pairs
preserved by the operation holds, on each slice of the top label and the twist, exactly at the pairs of parallel rows.
-/
theorem dirLabel_congruence (op : Fin q → Fin q → Fin q → Fin q) (v : CoreVisit.Of Wk) (col : Fin M.blocks)
    (hS : PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D v col))
    (htop : LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D v col) (CoreVisit.topOf Wk v))
    (htw : LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D v col) v.tw)
    (x : (Fin N → Fin q) → M.PRow)
    (hrep : ∀ z, CoreVisit.entryNZ Wk Ev ok D v col z →
      Ev.P.Represents (CoreVisit.entryOf Wk Ev v z col) (x z))
    (hred : ReducedFamily L.K Ev.P.rep)
    (E : (Fin N → Fin q) → (Fin N → Fin q) → Prop)
    (hE : ∀ a b c a' b' c', E a a' → E b b' → E c c' →
      E (tupleTernaryOperation op a b c) (tupleTernaryOperation op a' b' c'))
    (hD1 : ∀ z z', CoreVisit.entryNZ Wk Ev ok D v col z → CoreVisit.entryNZ Wk Ev ok D v col z' →
      CoreVisit.topOf Wk v z = CoreVisit.topOf Wk v z' → v.tw z = v.tw z' →
      (E z z' ↔ ∃ μ : L.K, μ ≠ 0 ∧ x z = μ • x z')) :
    LabelCongruence op (CoreVisit.entryNZ Wk Ev ok D v col) (dirLabel Wk Ev v col) := by
  -- on the support the entry is a ledger times a representative of the row
  have hval : ∀ z g r, CoreVisit.entryNZ Wk Ev ok D v col z →
      CoreVisit.entryOf Wk Ev v z col = some (some (g, r)) → x z = ((val g : L.Kˣ) : L.K) • Ev.P.rep r := by
    intro z g r hz hg
    have h := (hrep z hz).2
    rw [hg] at h
    exact h.symm
  -- equal labels on the support are equal codes
  have hcode : ∀ z z' g r g' r', CoreVisit.entryOf Wk Ev v z col = some (some (g, r)) →
      CoreVisit.entryOf Wk Ev v z' col = some (some (g', r')) →
      dirLabel Wk Ev v col z = dirLabel Wk Ev v col z' →
      r = r' ∧ CoreVisit.topOf Wk v z = CoreVisit.topOf Wk v z' ∧ v.tw z = v.tw z' := by
    intro z z' g r g' r' hg hg' hl
    rw [dirLabel_of_entry Wk Ev v col z hg, dirLabel_of_entry Wk Ev v col z' hg'] at hl
    have e := (coreDirCode Ev.P).injective (Fin.castSucc_injective _ hl)
    simp only [Prod.mk.injEq] at e
    exact e
  refine labelCongruence_of_pairs op _ _ (CoreVisit.topOf Wk v) v.tw E hS htop htw hE ?_ ?_ ?_
  · intro z z' hz hz' hl
    obtain ⟨-, -, g, r, hg⟩ := id hz
    obtain ⟨-, -, g', r', hg'⟩ := id hz'
    obtain ⟨rfl, ht, hh⟩ := hcode z z' g r g' r' hg hg' hl
    refine (hD1 z z' hz hz' ht hh).mpr ⟨((val g : L.Kˣ) : L.K) * ((val g' : L.Kˣ) : L.K)⁻¹,
      mul_ne_zero (Units.ne_zero _) (inv_ne_zero (Units.ne_zero _)), ?_⟩
    rw [hval z g r hz hg, hval z' g' r hz' hg', smul_smul, mul_assoc, inv_mul_cancel₀ (Units.ne_zero _), mul_one]
  · intro z z' hz hz' hl
    obtain ⟨-, -, g, r, hg⟩ := hz
    obtain ⟨-, -, g', r', hg'⟩ := hz'
    obtain ⟨-, ht, hh⟩ := hcode z z' g r g' r' hg hg' hl
    exact ⟨ht, hh⟩
  · intro z z' hz hz' hEz ht hh
    obtain ⟨μ, hμ, hx⟩ := (hD1 z z' hz hz' ht hh).mp hEz
    obtain ⟨-, -, g, r, hg⟩ := id hz
    obtain ⟨-, -, g', r', hg'⟩ := id hz'
    rw [hval z g r hz hg, hval z' g' r' hz' hg'] at hx
    have hr : r = r' := hred r r' (((val g : L.Kˣ) : L.K)⁻¹ * (μ * ((val g' : L.Kˣ) : L.K))) (by
      rw [← smul_smul, ← smul_smul, ← hx, smul_smul, inv_mul_cancel₀ (Units.ne_zero _), one_smul])
    subst hr
    rw [dirLabel_of_entry Wk Ev v col z hg, dirLabel_of_entry Wk Ev v col z' hg', ht, hh]

/-- **At a reached column the support of a visit is where its row is nonzero**, when the entries represent the rows on
the domain. -/
theorem entryNZ_iff_row (v : CoreVisit.Of Wk) (col : Fin M.blocks) (x : (Fin N → Fin q) → M.PRow)
    (hrep : ∀ z, ok v.row.ρ col → D z → Ev.P.Represents (CoreVisit.entryOf Wk Ev v z col) (x z))
    (z : Fin N → Fin q) :
    CoreVisit.entryNZ Wk Ev ok D v col z ↔ ok v.row.ρ col ∧ D z ∧ x z ≠ 0 := by
  constructor
  · rintro ⟨hok, hz, g, r, hg⟩
    refine ⟨hok, hz, ?_⟩
    have h := (hrep z hok hz).2
    rw [hg] at h
    rw [← h]
    exact smul_ne_zero (Units.ne_zero _) (Ev.P.rep_ne r)
  · rintro ⟨hok, hz, hx⟩
    refine ⟨hok, hz, ?_⟩
    obtain ⟨hn, h⟩ := hrep z hok hz
    rcases he : CoreVisit.entryOf Wk Ev v z col with _ | _ | ⟨g, r⟩
    · exact absurd he hn
    · rw [he] at h
      exact absurd h.symm hx
    · exact ⟨g, r, rfl⟩

/-- **The support of a visit at a column is preserved** (Lemma 14.36; `CoreNative.closed`) when, on
the domain, a relation
preserved by the operation together with the domain holds exactly where the row is nonzero (the diagonal of the pair
test, Lemma 12.7: `G(λ, λ) > 0` exactly for a nonzero row), and the entries represent the rows. -/
theorem entryNZ_preserved_of_diag (op : Fin q → Fin q → Fin q → Fin q) (v : CoreVisit.Of Wk)
    (col : Fin M.blocks) (x : (Fin N → Fin q) → M.PRow)
    (hrep : ∀ z, ok v.row.ρ col → D z → Ev.P.Represents (CoreVisit.entryOf Wk Ev v z col) (x z))
    (Δ : (Fin N → Fin q) → Prop) (hΔ : PreservesRelation op (fun z => D z ∧ Δ z))
    (hΔx : ∀ z, ok v.row.ρ col → D z → (Δ z ↔ x z ≠ 0)) :
    PreservesRelation op (CoreVisit.entryNZ Wk Ev ok D v col) := by
  intro z₁ z₂ z₃ h₁ h₂ h₃
  rw [entryNZ_iff_row Wk Ev ok D v col x hrep] at h₁ h₂ h₃ ⊢
  obtain ⟨hok, d₁, x₁⟩ := h₁
  obtain ⟨-, d₂, x₂⟩ := h₂
  obtain ⟨-, d₃, x₃⟩ := h₃
  obtain ⟨d, hd⟩ := hΔ z₁ z₂ z₃ ⟨d₁, (hΔx z₁ hok d₁).mpr x₁⟩ ⟨d₂, (hΔx z₂ hok d₂).mpr x₂⟩ ⟨d₃, (hΔx z₃ hok d₃).mpr x₃⟩
  exact ⟨hok, d, (hΔx _ hok d).mp hd⟩

end Native

end SymPlGH.Evaluation.Odd.Record
