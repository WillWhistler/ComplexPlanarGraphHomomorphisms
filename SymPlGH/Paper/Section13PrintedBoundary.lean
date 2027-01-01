module

public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Paper.Section13ConjugateClosedTransfer

/-!
# Finitely many lines at one printed boundary

A boundary records, for each terminal in the order of the outer face, its side and its degree class
(Section 13.1 of the paper); the weighted matrix has finitely many lines at a boundary if the values
of its gadgets at that boundary lie on finitely many lines. For the boundary of a placed operator
from the word `u` at the currents `p` to the word `v` at the currents `q` this is
`MarkedRectangularOperator.FiniteLinesAt R u v p q`: the nonzero tables of the placed operators of
the palette between these words and currents lie on finitely many lines.

* `FiniteLinesAt`, and `finiteLinesAt_of_rays`: the finiteness at all degree classes of the terminals
  implies it;
* `finite_serialPowerRays_of_supportedRead_at`: the positive powers of a realisable map on a wire
  lie on finitely many lines;
* `finiteLinesAt_coefficientExtend`: the finiteness over a larger field of coefficients.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Matrix Classical

variable {l r a b : ℕ} {P : Presentation l r}

/-- **Finitely many lines at a printed boundary**: the nonzero tables of the placed operators from
the word `u` at the currents `p` to the word `v` at the currents `q` lie on finitely many lines. -/
def FiniteLinesAt (R : ResiduePalette P) (u : Fin a → Bool) (v : Fin b → Bool)
    (p : Fin a → R.PortCurrent) (q : Fin b → R.PortCurrent) : Prop :=
  {ray | ∃ G : MarkedRectangularOperator R u v p q, G.gadget.tensor ≠ 0 ∧
    projectiveRay P.field.K G.gadget.tensor = ray}.Finite

variable {R : ResiduePalette P} {u : Fin a → Bool} {v : Fin b → Bool}
  {p : Fin a → R.PortCurrent} {q : Fin b → R.PortCurrent}

/-- Finitely many lines at all degree classes of the terminals give finitely many lines at one
boundary. -/
theorem finiteLinesAt_of_rays (finite : (ResidueBoundaryGadget.rays R (operatorContour u v)).Finite) :
    FiniteLinesAt R u v p q :=
  finite.subset fun _ ⟨G, live, read⟩ => ⟨G.gadget, live, read⟩

/-- Reading the tables of a family of placed operators at one boundary keeps finitely many lines. -/
theorem finite_linearRead_operatorRays {ι A : Type*} [AddCommGroup A] [Module P.field.K A]
    (G : ι → MarkedRectangularOperator R u v p q)
    (read : ((Fin (a + b) → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] A)
    (finite : FiniteLinesAt R u v p q) :
    (projectiveRay P.field.K '' Set.range (fun i => read (G i).gadget.tensor)).Finite := by
  let tensors := Set.range (fun i => (G i).gadget.tensor)
  have finiteTensors : (projectiveRay P.field.K '' tensors).Finite := by
    apply (finite.insert ⊥).subset
    rintro _ ⟨f, ⟨i, rfl⟩, rfl⟩
    change projectiveRay P.field.K (G i).gadget.tensor ∈ _
    by_cases live : (G i).gadget.tensor ≠ 0
    · exact Set.mem_insert_of_mem _ ⟨G i, live, rfl⟩
    · rw [not_ne_iff.mp live, projectiveRay_zero]
      exact Set.mem_insert _ _
  apply (finite_projectiveRay_image P.field.K read tensors finiteTensors).subset
  rintro _ ⟨x, ⟨i, rfl⟩, rfl⟩
  exact ⟨_, ⟨_, ⟨i, rfl⟩, rfl⟩, rfl⟩

section Powers

variable {n : ℕ} {word : Fin n → Bool} {current : Fin n → R.PortCurrent}
  {I : Type} [Fintype I] [DecidableEq I]

private def entriesAtCut' (number : I ↪ (Fin n → Fin l ⊕ Fin r)) :
    ((Fin (n+n) → Fin l ⊕ Fin r) → P.field.K) →ₗ[P.field.K] (I × I → P.field.K) where
  toFun f p := f (operatorContour (number p.2) (number p.1))
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

/-- Finitely many lines at the boundary of a placed operator on a word give finitely many lines of
the positive powers of any nonzero rescaling of its read. -/
theorem finite_serialPowerRays_of_typedRead_at (G : MarkedRectangularOperator R word word current current)
    (number : I ↪ (Fin n → Fin l ⊕ Fin r))
    (complete : ∀ pins, (∀ j, shoreSide (pins j) = word j) → pins ∈ Set.range number)
    (embed : P.field.K →+* ℂ) (A : Matrix I I ℂ) (scale : ℂ) (live : scale ≠ 0)
    (read : (G.table.submatrix number number).map embed = scale • A)
    (finite : FiniteLinesAt R word word current current) :
    (Set.range (fun k : ℕ => projectiveRay ℂ (A ^ (k+1)))).Finite := by
  let f (k : ℕ) := entriesAtCut' number (G.positiveSerialPowers k).gadget.tensor
  have reads := finite_linearRead_operatorRays (fun k => G.positiveSerialPowers k)
    (entriesAtCut' number) finite
  change (projectiveRay P.field.K '' Set.range f).Finite at reads
  have embedded := finite_projectiveRays_coefficientMap embed (Set.range f) reads
  let assemble := (matrixFromEntries : (I × I → ℂ) ≃ₗ[ℂ] Matrix I I ℂ).toLinearMap
  apply (finite_projectiveRay_image ℂ assemble _ embedded).subset
  rintro _ ⟨k, rfl⟩
  refine ⟨assemble (embed ∘ f k), ⟨_, ⟨f k, Set.mem_range_self k, rfl⟩, rfl⟩, ?_⟩
  change projectiveRay ℂ (((G.positiveSerialPowers k).table.submatrix number number).map embed) = _
  rw [table_positiveSerialPowers G number complete, Matrix.map_pow, read, smul_pow,
    projectiveRay_smul_nonzero ℂ _ (pow_ne_zero _ live)]

/-- **The powers of a realisable map lie on finitely many lines** when the weighted matrix has
finitely many lines at the boundary of its placed operator. -/
theorem finite_serialPowerRays_of_supportedRead_at
    (G : MarkedRectangularOperator R word word current current)
    (embed : P.field.K →+* ℂ) (J : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ) (iso : Jᴴ*J=1)
    (A : Matrix I I ℂ) (s : ℂ) (live : s ≠ 0)
    (read : G.table.map embed = s • (J*A*Jᴴ))
    (finite : FiniteLinesAt R word word current current) :
    (Set.range fun k : ℕ => projectiveRay ℂ (A^(k+1))).Finite := by
  let H := J*A*Jᴴ
  have full := G.finite_serialPowerRays_of_typedRead_at (Function.Embedding.refl _)
    (fun x _ => ⟨x,rfl⟩) embed H s live read finite
  have power (k : ℕ) : H^(k+1) = J*A^(k+1)*Jᴴ := by
    induction k with
    | zero => simp only [Nat.zero_add,pow_one,H]
    | succ k ih =>
      rw [pow_succ H (k+1),ih,pow_succ A (k+1)]
      change (J*A^(k+1)*Jᴴ)*(J*A*Jᴴ) = J*(A^(k+1)*A)*Jᴴ
      calc
        _ = J*A^(k+1)*(Jᴴ*J)*A*Jᴴ := by simp only [Matrix.mul_assoc]
        _ = _ := by rw [iso,Matrix.mul_one,Matrix.mul_assoc J]
  let powers := Set.range (fun k : ℕ => H^(k+1))
  have fullRays : (projectiveRay ℂ '' powers).Finite := by
    simpa only [powers,← Set.range_comp,Function.comp_def] using full
  apply (finite_projectiveRay_image ℂ (supportCongruence Jᴴ) powers fullRays).subset
  rintro _ ⟨k,rfl⟩
  refine ⟨supportCongruence Jᴴ (H^(k+1)),⟨_,Set.mem_range_self k,rfl⟩,?_⟩
  congr 1
  change Jᴴ * H^(k+1) * (Jᴴ)ᴴ = A^(k+1)
  rw [power,Matrix.conjTranspose_conjTranspose]
  calc
    _ = (Jᴴ*J) * A^(k+1) * (Jᴴ*J) := by simp only [Matrix.mul_assoc]
    _ = _ := by rw [iso,Matrix.one_mul,Matrix.mul_one]

/-- The powers of a map in the bank at the boundary of a wire lie on finitely many lines. -/
theorem finitePowerRays_of_mem_currentCodeMapBank_at (J : Matrix (Fin n → Fin l ⊕ Fin r) I ℂ)
    (iso : Jᴴ * J = 1) (finite : FiniteLinesAt R word word current current)
    {M : Matrix I I ℂ} (placed : M ∈ R.currentCodeMapBank word word current current J J) :
    (Set.range fun k : ℕ => projectiveRay ℂ (M^(k+1))).Finite := by
  obtain ⟨G, s, live, table⟩ := placed
  exact G.finite_serialPowerRays_of_supportedRead_at P.field.complexEmbedding J iso M
    (P.field.complexEmbedding s) ((map_ne_zero _).mpr live) table finite

end Powers

variable {F : ExactFieldPresentation} (lift : P.field.K →+* F.K)

/-- **Finitely many lines over a larger field of coefficients**: every placed operator over the
larger field is the extension of one over the given field, with the mapped table. -/
theorem finiteLinesAt_coefficientExtend (finite : FiniteLinesAt R u v p q) :
    FiniteLinesAt (R.coefficientExtend lift) u v p q := by
  let values : Set ((Fin (a + b) → Fin l ⊕ Fin r) → P.field.K) :=
    {f | ∃ G : MarkedRectangularOperator R u v p q, G.gadget.tensor ≠ 0 ∧ G.gadget.tensor = f}
  have valuesFinite : (projectiveRay P.field.K '' values).Finite := finite.subset (by
    rintro f ⟨g, ⟨G, live, equal⟩, rfl⟩
    exact ⟨G, live, congrArg (projectiveRay P.field.K) equal⟩)
  apply (finite_projectiveRays_coefficientMap lift values valuesFinite).subset
  rintro line ⟨H, live, read⟩
  obtain ⟨G, rfl⟩ := exists_coefficientExtend_eq lift H
  have retained : (G.coefficientExtend lift).gadget.tensor = lift ∘ G.gadget.tensor :=
    funext (G.gadget.coefficientExtend_tensor lift)
  have oldLive : G.gadget.tensor ≠ 0 := by
    intro zero
    apply live
    rw [retained, zero]
    funext pins
    simp
  exact ⟨lift ∘ G.gadget.tensor, ⟨G.gadget.tensor, ⟨G, oldLive, rfl⟩, rfl⟩,
    (congrArg (projectiveRay F.K) retained).symm.trans read⟩

end SymPlGH.TwoSorted.MarkedRectangularOperator
