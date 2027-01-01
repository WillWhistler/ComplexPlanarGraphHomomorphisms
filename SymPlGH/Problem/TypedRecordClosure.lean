module

public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# Typed native records on the disjoint union alphabet

A sort profile is active at the variables of the typed record.
Variables without a sort requirement can be left free. Conflicting
requirements in a join or identification give the zero function.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Problem.CaiChen
open SymPlGH.Statement (Presentation)
open scoped Classical

variable {d : ℕ} {LabelSort : Type} (sortOf : Fin d → LabelSort)

/-- Each active coordinate takes its label from its own sort. -/
def MatchesRecordSorts {n : ℕ} (word : Fin n → Option LabelSort) (a : Fin n → Fin d) : Prop :=
  ∀ i s, word i = some s → sortOf (a i) = s

/-- Declared sorts are respected by the variable address map. -/
def RespectsRecordSorts {n m : ℕ} (source : Fin n → Option LabelSort) (target : Fin m → Option LabelSort)
    (index : Fin n → Fin m) : Prop :=
  ∀ i s, source i = some s → target (index i) = some s

/-- Operations within a typed frame. A pullback reads the original
anchors through the address map, with a separate guard for new sites.
An untyped, unused site is represented by `none`. -/
structure TypedRecordFamily (P : Presentation d) (sortOf : Fin d → LabelSort) where
  records {n : ℕ} : (Fin n → Option LabelSort) → Set ((Fin n → Fin d) → P.K)
  supported {n : ℕ} {word : Fin n → Option LabelSort} {f : (Fin n → Fin d) → P.K} :
    f ∈ records word → ∀ a, f a ≠ 0 → MatchesRecordSorts sortOf word a
  one (n : ℕ) : (fun _ => 1) ∈ records (fun _ : Fin n => none)
  product {n : ℕ} {word : Fin n → Option LabelSort} {f g : (Fin n → Fin d) → P.K} :
    f ∈ records word → g ∈ records word → (fun a => f a * g a) ∈ records word
  pullback {n m : ℕ} {source : Fin n → Option LabelSort} {target : Fin m → Option LabelSort}
    {f : (Fin n → Fin d) → P.K} (index : Fin n → Fin m) :
    RespectsRecordSorts source target index → f ∈ records source →
    (fun a => if MatchesRecordSorts sortOf target a then f (a ∘ index) else 0) ∈ records target
  sumLast {n : ℕ} {word : Fin (n+1) → Option LabelSort} {f : (Fin (n+1) → Fin d) → P.K} :
    f ∈ records word → (fun a => ∑ c : Fin d, f (Fin.snoc a c)) ∈ records (word ∘ Fin.castSucc)

namespace TypedRecordFamily

variable {P : Presentation d} {sortOf : Fin d → LabelSort} (F : TypedRecordFamily P sortOf)

private def admitted (n : ℕ) : Set ((Fin n → Fin d) → P.K) :=
  {f | f = 0 ∨ ∃ word : Fin n → Option LabelSort, f ∈ F.records word}

end TypedRecordFamily
end SymPlGH.Record
