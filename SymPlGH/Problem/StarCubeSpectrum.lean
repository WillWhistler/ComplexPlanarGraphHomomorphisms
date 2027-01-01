module

public import SymPlGH.Problem.FourierStarReadout
public import SymPlGH.Problem.StarCubeColumnAgreement
public import SymPlGH.Problem.Odd.OddSpectrumChartReordering

/-!
# Full character charts for a flat star cube

Restriction to any of the subgroup sides distinguishes the same
column fibres. Hadamard orthogonality makes every character of
that side occur, so restriction is a full dual chart.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open scoped Classical

variable {q : ℕ} {A G I : Type*}
variable [AddCommGroup A] [Fintype A] [AddCommGroup G] [Finite G]

/-- Restriction of an ambient character is an additive map on the dual. -/
def characterRestriction (side : AddSubgroup A) : AddChar A ℂ →+ AddChar side ℂ where
  toFun ψ := ψ.compAddMonoidHom side.subtype
  map_zero' := by ext; rfl
  map_add' _ _ := by ext; rfl

/-- A translated Hadamard row subgroup sees each character of the
subgroup among the column restrictions. -/
theorem surjective_characterColumnRestriction
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (side : AddSubgroup A) (row : side ↪ Fin q) (base : G) (embed : A →+ G)
    (column : Fin q → AddChar G ℂ)
    (entry : ∀ a j, H (row a) j = column j (base + embed a.val)) :
    Function.Surjective (fun j => (column j).compAddMonoidHom (embed.comp side.subtype)) := by
  let label (j : Fin q) := (column j).compAddMonoidHom (embed.comp side.subtype)
  intro ψ
  have count := card_characterColumnFibre_mul_eq_order H hadamard row base embed column label
    (Equiv.refl _) entry (fun _ _ => rfl) ψ
  have positive : 0 < Nat.card {j // label j = ψ} := by
    have qPositive := (row 0).isLt.pos
    by_contra! empty
    rw [Nat.eq_zero_of_le_zero empty, zero_mul] at count
    exact qPositive.ne' count.symm
  obtain ⟨j⟩ := (Nat.card_pos_iff.mp positive).1
  exact ⟨j.val, j.property⟩

/-- Full character restriction on a subgroup supplies the chart of
a represented finite spectrum whenever that restriction separates
the spectrum. -/
theorem exists_characterRestrictionChart
    (H : Matrix (Fin q) (Fin q) ℂ) (hadamard : H.IsHadamard)
    (side : AddSubgroup A) (row : side ↪ Fin q) (base : G) (embed : A →+ G)
    (column : Fin q → AddChar G ℂ)
    (entry : ∀ a j, H (row a) j = column j (base + embed a.val))
    (spectrum : I ↪ AddChar A ℂ) (label : Fin q → I) (onto : Function.Surjective label)
    (labels : ∀ j, (column j).compAddMonoidHom embed = spectrum (label j))
    (separates : ∀ j k,
      (column j).compAddMonoidHom (embed.comp side.subtype) =
        (column k).compAddMonoidHom (embed.comp side.subtype) → label j = label k) :
    ∃ chart : SpectrumChart spectrum (AddChar side ℂ),
      ∀ ψ, chart.read ψ = ψ.compAddMonoidHom side.subtype := by
  let read := characterRestriction side
  have readLabel (j : Fin q) : read (spectrum (label j)) =
      (column j).compAddMonoidHom (embed.comp side.subtype) := by
    rw [← labels j]
    rfl
  have inj : Function.Injective (read ∘ spectrum) := by
    intro a b eq
    obtain ⟨j, rfl⟩ := onto a
    obtain ⟨k, rfl⟩ := onto b
    simp only [Function.comp_apply, readLabel] at eq
    exact separates j k eq
  have surj : Function.Surjective (read ∘ spectrum) := by
    intro ψ
    obtain ⟨j, eq⟩ := surjective_characterColumnRestriction H hadamard side row base embed column entry ψ
    exact ⟨label j, (readLabel j).trans eq⟩
  exact ⟨⟨read, Equiv.ofBijective (read ∘ spectrum) ⟨inj, surj⟩, fun _ => rfl⟩, fun _ => rfl⟩

namespace FlatStarCube

variable {H : Matrix (Fin q) (Fin q) ℂ} {Q : FlatStarCube H}
variable {coord : Fin q ↪ G} (column : Fin q → AddChar G ℂ)

/-- Agreement on all three subgroup sides is agreement on their
generated subgroup. -/
theorem columnRestriction_eq_of_agree_on_subgroups
    (L₁ L₂ L₃ : AddSubgroup G) (j k : Fin q)
    (a₁ : ∀ x : L₁, (column j - column k) x.val = 1)
    (a₂ : ∀ x : L₂, (column j - column k) x.val = 1)
    (a₃ : ∀ x : L₃, (column j - column k) x.val = 1) :
    (column j).compAddMonoidHom (L₁ ⊔ L₂ ⊔ L₃).subtype =
      (column k).compAddMonoidHom (L₁ ⊔ L₂ ⊔ L₃).subtype := by
  ext x
  change column j x.val = column k x.val
  obtain ⟨u, c, join⟩ := AddSubgroup.mem_sup'.mp x.property
  obtain ⟨a, b, pair⟩ := AddSubgroup.mem_sup'.mp u.property
  have neutral : (column j - column k) x.val = 1 := by
    rw [← join, ← pair, AddChar.map_add_eq_mul, AddChar.map_add_eq_mul, a₁, a₂, a₃, mul_one, mul_one]
  rw [AddChar.sub_apply'] at neutral
  exact (div_eq_one_iff_eq (norm_ne_zero_iff.mp (((column k).norm_apply x.val).trans_ne one_ne_zero))).mp neutral

/-- Equality of two restricted characters means their ratio is one
on the subgroup. -/
theorem ratio_one_of_columnRestriction_eq (S : AddSubgroup G) (j k : Fin q)
    (same : (column j).compAddMonoidHom S.subtype = (column k).compAddMonoidHom S.subtype) :
    ∀ u : S, (column j - column k) u.val = 1 := by
  intro u
  have equal : column j u.val = column k u.val := DFunLike.congr_fun same u
  rw [AddChar.sub_apply', equal,
    div_self (norm_ne_zero_iff.mp (((column k).norm_apply u.val).trans_ne one_ne_zero))]

end FlatStarCube

end SymPlGH.TwoSorted
