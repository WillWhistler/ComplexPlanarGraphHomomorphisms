module

public import SymPlGH.Problem.Marked.MarkedTypedCutRead
public import SymPlGH.Problem.CaiChen.CaiChenClosedRecordFamily

/-!
# Closed reader records on one actual anchored frame

For each arity the native records use a fixed ordered boundary and
one exact linear read. The productive operations must return actual
placed records on that same frame, with a common scalar for the full
read. Their scalar multiples form the closed family used by the
Cai–Chen evaluator. Finite raw type pays for its ray bound.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH SymPlGH.Core SymPlGH.Problem.CaiChen
open scoped Classical BigOperators

variable {l r d : ℕ} {P : Presentation l r}

/-- An anchored reader's actual record operations. The linear read
includes the same fixed output character for all records of its arity. -/
structure PlacedReaderRecordFrame (R : ResiduePalette P) (d : ℕ) where
  ports : ℕ → ℕ
  word : ∀ n, Fin (ports n) → Bool
  read : ∀ n, ((Fin (ports n) → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] ((Fin n → Fin d) → P.field.K)
  admitted : ∀ n, ResidueBoundaryGadget R (word n) → Prop
  one : ∀ n, ∃ G : ResidueBoundaryGadget R (word n), admitted n G ∧
    ∃ s : P.field.Kˣ, (s : P.field.K) • read n G.tensor = fun _ => 1
  product : ∀ n (G H : ResidueBoundaryGadget R (word n)), admitted n G → admitted n H →
    ∃ J : ResidueBoundaryGadget R (word n), admitted n J ∧
      ∃ s : P.field.Kˣ, (s : P.field.K) • read n J.tensor = fun x => read n G.tensor x * read n H.tensor x
  reindex : ∀ n m (index : Fin n → Fin m) (G : ResidueBoundaryGadget R (word n)), admitted n G →
    ∃ H : ResidueBoundaryGadget R (word m), admitted m H ∧
      ∃ s : P.field.Kˣ, (s : P.field.K) • read m H.tensor = fun x => read n G.tensor (x ∘ index)
  sumLast : ∀ n (G : ResidueBoundaryGadget R (word (n+1))), admitted (n+1) G →
    ∃ H : ResidueBoundaryGadget R (word n), admitted n H ∧
      ∃ s : P.field.Kˣ, (s : P.field.K) • read n H.tensor = fun x => ∑ i : Fin d, read (n+1) G.tensor (Fin.snoc x i)

namespace PlacedReaderRecordFrame

variable {R : ResiduePalette P} (F : PlacedReaderRecordFrame R d)

/-- Each function is a scalar multiple of an actual, read tensor. -/
def functions (n : ℕ) : Set ((Fin n → Fin d) → P.field.K) :=
  {f | ∃ G : ResidueBoundaryGadget R (F.word n), F.admitted n G ∧ ∃ s : P.field.K, f = s • F.read n G.tensor}

/-- Linear reading from one fixed physical boundary is enough for the
finite frame, including a zero entry or a vanishing scalar. -/
theorem finite_rays (n : ℕ) (finite : (ResidueBoundaryGadget.rays R (F.word n)).Finite) :
    (projectiveRay P.field.K '' F.functions n).Finite := by
  let gadgets := { G : ResidueBoundaryGadget R (F.word n) // F.admitted n G }
  have reads := ResidueBoundaryGadget.finite_linearRead_rays (R := R)
    (fun G : gadgets => G.val) (F.read n) finite
  apply (reads.insert ⊥).subset
  rintro _ ⟨_, ⟨G,admitted,s,rfl⟩, rfl⟩
  by_cases live : s = 0
  · rw [live, zero_smul, projectiveRay_zero]
    exact Set.mem_insert _ _
  · rw [projectiveRay_smul_nonzero P.field.K s live]
    exact Set.mem_insert_of_mem _ ⟨_, ⟨⟨G,admitted⟩,rfl⟩,rfl⟩

end PlacedReaderRecordFrame
end SymPlGH.TwoSorted
