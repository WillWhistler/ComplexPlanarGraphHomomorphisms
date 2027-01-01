module

public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily
public import SymPlGH.Core.MalTsevQuotientLabels

/-!
# A native positive test gives a quotient congruence

Use the same Mal'tsev operation on the two independent assignment
words of the test. The diagonal gives the support and the full
test preserves equality of attained line labels.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Record

open SymPlGH SymPlGH.Core SymPlGH.Problem.CaiChen
open SymPlGH.Statement (Presentation)

variable {d n : ℕ} {Q : Type*}

local notation "Word" => Fin n → Fin d

private theorem tupleTernaryOperation_append (op : Fin d → Fin d → Fin d → Fin d)
    (a b c x y z : Word) :
    tupleTernaryOperation op (Fin.append a x) (Fin.append b y) (Fin.append c z) =
      Fin.append (tupleTernaryOperation op a b c) (tupleTernaryOperation op x y z) := by
  funext i
  refine Fin.addCases ?_ ?_ i <;> intro j <;>
    simp only [tupleTernaryOperation, Fin.append_left, Fin.append_right]

/-- A detector that is nonzero precisely on equal live lines supplies
both closure facts needed to compute the quotient-last frame. -/
theorem nativeSandwich_support_and_congruence (P : Presentation d)
    (op : Fin d → Fin d → Fin d → Fin d)
    (test : (Fin (n+n) → Fin d) → P.K)
    (preserved : PreservesRelation op (fun a => test a ≠ 0))
    (support : Word → Prop) (label : Word → Q)
    (exactTest : ∀ a b, test (Fin.append a b) ≠ 0 ↔ support a ∧ support b ∧ label a = label b) :
    PreservesRelation op support ∧ LabelCongruence op support label := by
  have compare (a b c x y z : Word)
      (ha : support a) (hb : support b) (hc : support c)
      (hx : support x) (hy : support y) (hz : support z)
      (equalA : label a = label x) (equalB : label b = label y) (equalC : label c = label z) :
      support (tupleTernaryOperation op a b c) ∧ support (tupleTernaryOperation op x y z) ∧
        label (tupleTernaryOperation op a b c) = label (tupleTernaryOperation op x y z) := by
    have live := preserved (Fin.append a x) (Fin.append b y) (Fin.append c z)
      ((exactTest a x).mpr ⟨ha,hx,equalA⟩) ((exactTest b y).mpr ⟨hb,hy,equalB⟩)
      ((exactTest c z).mpr ⟨hc,hz,equalC⟩)
    change test (tupleTernaryOperation op (Fin.append a x) (Fin.append b y) (Fin.append c z)) ≠ 0 at live
    rw [tupleTernaryOperation_append] at live
    exact (exactTest _ _).mp live
  refine ⟨?_,?_⟩
  · intro a b c ha hb hc
    exact (compare a b c a b c ha hb hc ha hb hc rfl rfl rfl).1
  · intro a b c x y z ha hb hc hx hy hz equalA equalB equalC
    exact (compare a b c x y z ha hb hc hx hy hz equalA equalB equalC).2.2

end SymPlGH.Record
