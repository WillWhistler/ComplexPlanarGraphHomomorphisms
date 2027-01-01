module

public import SymPlGH.Evaluation.Ordinary.Record.Strands.CutFrames
public import SymPlGH.Evaluation.Ordinary.Record.Strands.CupGauge

@[expose] public section

attribute [local simp] Function.swap

/-!
# The cups at the cut are the matchings of the cup partners

See Section 17. In a gauge given on the letters in which the cup of every
letter is the matching of a bijection of the coordinates (`exists_cutLetterGauge`), and with the frames at the cut
(`cutFr`), the entry of the cup of a letter between a coordinate of `x*` at `(l, m)` and a coordinate of `x` at
`(m, l)` is one exactly when their grades are inverse and their tuples reversed (`cut_hcupM`): on `A` the bijection
matches the coordinates whose tags correspond under the involution of the partner tags, which inverts the grades and
which the strands of `A` carry reversed; on a typed `X` the bijection keeps the numbering, which is the number of the
frames; a line has one coordinate at its labels. This is the hypothesis of the pure-cup form of the frames at the cut
(`cut_pureCupForm`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

namespace Ribbon

open SymPlGH.Decision.Spaces Word SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Odd.Record Strand LabelProp CodeLegs
open Matrix
open scoped Matrix BigOperators

section Cut

attribute [local instance] LabelledSuperFibre.idxFintype LabelledSuperFibre.idxDecEq

variable {G : Type} [CommGroup G] [DecidableEq G] {N : ℕ} [NeZero N] {W : Type}
  {Lp : PlanarCounting.Statement.ExactFieldPresentation} {T : TypedRecordTables Lp} (ρ : CompiledRoles T N W)
  {n : ℕ} [NeZero n] {d : ℕ} (tagTr : Fin d → G)
  {ι : Type} {F : Alphabet (Option ι)} {J₀ : Type} [Fintype J₀] [DecidableEq J₀] [MulAction G J₀]
  (lineR : LineLetter N → Equiv.Perm J₀) (trXL : Bool → J₀ → J₀ → G)
  {line neutral evenSort : Option ι → Prop} {reader : ∀ W : Word (Option ι), Set (Mat F.dim W W)}
  {R : RegularFibre F J₀} (P : PlainPalette R line neutral evenSort reader)
  (V : ∀ (y : Option ι) (l m : J₀), Matrix (R.Idx (.letter y) l m) (R.Idx (.letter y) l m) ℂ)
  (hV : ∀ y l m, (V y l m)ᴴ * V y l m = 1 ∧ V y l m * (V y l m)ᴴ = 1)
  (σ' : Fin T.letters → ι)
  {Gy : Option ι → Type} [∀ y, Fintype (Gy y)] [∀ y, DecidableEq (Gy y)]
  (Tf : ∀ y, Gy y → ∀ a b, Matrix (R.Idx (.letter y) a b) (R.Idx (.letter y) a b) ℂ)
  {M : Option ι → ℕ} (grOf : ∀ y, Gy y → G) (tagged : Option ι → Prop)
  (fam : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Gy y)
  (mult : ∀ y (l l' : J₀), R.Idx (.letter y) l l' → Fin (M y))
  (tagIx : ∀ x : Fin T.letters, Fin d → Gy (someL σ' x))
  (enc : ∀ x : Fin T.letters, J₀ × J₀ × Gy (someL σ' x) × Fin (M (someL σ' x)) ↪ Fin n)
  (encA : ∀ x : Fin T.letters, J₀ × Gy (someL σ' x) ↪ Fin n) {K : ℕ} (encX : J₀ × J₀ × Fin K ↪ Fin n)
  (hK : ∀ y, M y ≤ K) (ιA : ∀ y, Gy y → Gy y)

/-- A coordinate of the total fibre of a letter at labels `(l, m)` is the numbered coordinate of its index there. -/
theorem exists_tot_of_labels (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (x : Fin T.letters)
    (s : Fin (pdim Φ (someL σ') x)) (l m : J₀) (h : coordLabels Φ (someL σ') x s = (l, m)) :
    ∃ j : Φ.Idx (.letter (someL σ' x)) l m, s = totEquiv Φ (someL σ') x ⟨(l, m), j⟩ := by
  obtain ⟨⟨⟨a, b⟩, j⟩, rfl⟩ := (totEquiv Φ (someL σ') x).surjective s
  simp only [coordLabels, Equiv.symm_apply_apply] at h
  obtain ⟨rfl, rfl⟩ := Prod.mk.inj h
  exact ⟨j, rfl⟩

omit [CommGroup G] [DecidableEq G] [MulAction G J₀] in
/-- The total grade of an index from its gauge grades. -/
theorem grT_tot (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader)
    (gr : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → G) (x : Fin T.letters) (l m : J₀)
    (j : Φ.Idx (.letter (someL σ' x)) l m) :
    grT Φ (someL σ') gr x (totEquiv Φ (someL σ') x ⟨(l, m), j⟩) = gr x l m j := by
  unfold grT
  rw [Equiv.symm_apply_apply]

omit [NeZero n] in
/-- The total tuple of an index from its gauge tuples. -/
theorem tupT_tot (Φ : LabelledSuperFibre F J₀ line neutral evenSort reader) (s : Fin T.letters → ℕ)
    (tup : ∀ x (l l' : J₀), Φ.Idx (.letter (someL σ' x)) l l' → Fin (s x) → Fin n) (x : Fin T.letters) (l m : J₀)
    (j : Φ.Idx (.letter (someL σ' x)) l m) :
    tupT Φ (someL σ') s tup x (totEquiv Φ (someL σ') x ⟨(l, m), j⟩) = tup x l m j := by
  unfold tupT
  rw [Equiv.symm_apply_apply]

set_option hygiene false in
local notation "GG" => (FibreGauge.ofLetters R V hV)

set_option hygiene false in
local notation "CTup" => (cutTup ρ P GG σ' fam mult enc encA encX hK ιA)

end Cut

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
