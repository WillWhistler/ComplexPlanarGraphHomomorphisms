module

public import SymPlGH.Decision.GroupBound.Idempotent
public import SymPlGH.Decision.Even.Bound.BankChannels
public import SymPlGH.Decision.Even.Bound.Cyclotomic
public import SymPlGH.Even.Direct.Table.TableVacua

/-!
# At most `3^(b q⁴)` currents per bank

Theorem 42.2 (at finite type at most `P` currents per bank are used,
`P = 3^(b q⁴)`, `b = φ(h)`), with Lemma 42.3.

The channels of the currents of a bank form a finite group with identity `E_{Q'}`
(`Bound.BankChannels`), the channel recovers the current, and the entries of every channel lie in a
fixed number field `T` (`card_label_le_of_field`): restricted to the range of the identity the channels
form a finite subgroup of `GL_t(T)`, `t ≤ q²`, of order at most `3^(b t²)`, `b` the degree of `T`
(`GroupBound.card_le_of_idempotent`).

At a cyclic presentation with tag period `N` every table, hence every channel, has its entries in
`ℚ(ζ_N)` (`Bound.Cyclotomic`), of degree `φ(N)` over `ℚ`. So a bank on a shore with `q` colours has at
most `3^(φ(N) q⁴)` currents (`card_label_le`, `card_tableBank_le`). The text's `b = φ(h)` is `φ(N)`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Even.Bound

open SymPlGH.TwoSorted SymPlGH SymPlGH.Decision.GroupBound Module
open scoped Matrix

section Field

variable {l r : ℕ} {P : Presentation l r} {R : ResiduePalette P}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin l ⊕ Fin r)}
  {embed : P.field.K →+* ℂ} {C : NativeUniformCodeModel R side colour embed}
  (B : NativeBankShoreData C)

/-- **The bank bound over a number field containing the channels** (Section 42). -/
theorem card_label_le_of_field (T : IntermediateField ℚ ℂ) [FiniteDimensional ℚ T]
    (hT : ∀ x p q, bankChannel B x p q ∈ T) :
    Nat.card B.Label ≤ 3 ^ (finrank ℚ T * Fintype.card I ^ 4) := by
  classical
  let ι : T →+* ℂ := (IntermediateField.val T).toRingHom
  let M : B.Label → Matrix (I × I) (I × I) T := fun x p q => ⟨bankChannel B x p q, hT x p q⟩
  have hM : ∀ x, (M x).map ι = bankChannel B x := fun x => by ext p q; rfl
  have hinj : Function.Injective fun A : Matrix (I × I) (I × I) T => A.map ι :=
    Matrix.map_injective fun a b h => Subtype.ext h
  have Minj : Function.Injective M := fun x y h =>
    bankChannel_injective B (by rw [← hM x, ← hM y, h])
  have hfin : Finite B.Label := ActualCurrentBank.finite B.finiteHost
  have hS : (Set.range M).Finite := Set.finite_range M
  obtain ⟨z₁, hz₁⟩ := exists_bankChannel_one B
  have hmap : ∀ A A' : Matrix (I × I) (I × I) T, (A * A').map ι = A.map ι * A'.map ι :=
    fun A A' => Matrix.map_mul
  have hbound := card_le_of_idempotent hS (e := M z₁) ⟨z₁, rfl⟩
    (by
      rintro _ ⟨x, rfl⟩ _ ⟨y, rfl⟩
      obtain ⟨z, hz⟩ := exists_bankChannel_mul B x y
      exact ⟨z, hinj (show (M z).map ι = (M x * M y).map ι by rw [hM z, hz, hmap, hM x, hM y])⟩)
    (by
      rintro _ ⟨x, rfl⟩
      exact hinj (show (M z₁ * M x).map ι = (M x).map ι by
        rw [hmap, hM z₁, hM x, hz₁, one_mul_bankChannel]))
    (by
      rintro _ ⟨x, rfl⟩
      exact hinj (show (M x * M z₁).map ι = (M x).map ι by
        rw [hmap, hM z₁, hM x, hz₁, bankChannel_mul_one]))
    (by
      rintro _ ⟨x, rfl⟩
      obtain ⟨y, hy⟩ := exists_bankChannel_inv B x
      exact ⟨M y, ⟨y, rfl⟩, hinj (show (M x * M y).map ι = (M z₁).map ι by
        rw [hmap, hM x, hM y, hy, hM z₁, hz₁])⟩)
  have h4 : Fintype.card (I × I) ^ 2 = Fintype.card I ^ 4 := by rw [Fintype.card_prod]; ring
  rw [Nat.card_range_of_injective Minj, h4] at hbound
  exact hbound

end Field

section Cyclic

variable {q : ℕ} {P : Presentation q q} {R : ResiduePalette P} {D : FramedProductData P R} {period : ℕ}
  {I : Type} [Fintype I] [DecidableEq I] [Nonempty I] {side : Bool} {colour : I ↪ (Fin q ⊕ Fin q)}
  {C₀ : NativeUniformCodeModel D.residuePalette side colour D.presentation.field.complexEmbedding}

/-- **At most `3^(φ(N) q⁴)` currents per bank** (Theorem 42.2, `P = 3^(b q⁴)`): at a cyclic presentation
with tag period `N`, the currents of a bank on a shore with colour set `I` number at most
`3^(φ(N) |I|⁴)`. -/
theorem card_label_le (Cy : FramedCyclicPresentation D period) (B : NativeBankShoreData C₀) :
    Nat.card B.Label ≤ 3 ^ (Nat.totient Cy.tagPeriod * Fintype.card I ^ 4) := by
  have hN := Cy.tag_period_positive
  have : FiniteDimensional ℚ (cycField Cy.tagPeriod) := finiteDimensional_cycField hN
  have h := card_label_le_of_field B (cycField Cy.tagPeriod) fun x p p' =>
    nativeAnchoredChannel_mem (cycField Cy.tagPeriod)
      (fun G y z => cyclic_table_mem Cy _ G y z) x.selected.channel p p'
  rwa [finrank_cycField hN] at h

end Cyclic

section Table

open SymPlGH.Record.Direct

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  (DL : NativeBankShoreData L) (DR : NativeBankShoreData T)

/-- **At most `3^(φ(N) q⁴)` currents in each bank of the replay table** (Section 42), `N` the tag period
of a cyclic presentation of the datum and `q` its order. -/
theorem card_tableBank_le {entryPeriod : ℕ} (Cy : FramedCyclicPresentation D entryPeriod) (s : Bool) :
    Fintype.card (TableBank DL DR s) ≤ 3 ^ (Nat.totient Cy.tagPeriod * q ^ 4) := by
  rw [Fintype.card_eq_nat_card]
  cases s
  · have h := card_label_le Cy DL
    rw [Fintype.card_fin] at h
    exact h
  · have h := card_label_le Cy DR
    rw [Fintype.card_fin] at h
    exact h

end Table

end SymPlGH.Decision.Even.Bound
