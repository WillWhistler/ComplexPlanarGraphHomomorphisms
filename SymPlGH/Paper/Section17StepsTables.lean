module

public import SymPlGH.Paper.Section17StepsTablesScheme
public import SymPlGH.Paper.Section13LabelTables
public import SymPlGH.Evaluation.Summation.Ratios

/-!
# Lemma 17.14 (tables)

A closed diagram of structural maps with `k` label legs on the label wire of the grades (the code `s`, whose numbers
are the grades), led to its left side (`Valued`, on `Lpow k`), has at a base point `z` its *table*: the function of
the numbers `(γ₁, …, γ_k)` obtained by putting at the `j`th leg the wire numbered `γ_j` (the adjoint of `atnum γ_j`)
and reading the resulting central element at `z` (`table`).

The diagrams with `k` legs, their values (the maps themselves, at the one boundary `Lpow k`) and the reading form a
scheme of label tables (`tableScheme`, Section 13.8): the constant table is the table of the row of ones, the product
of two tables is the table of the two diagrams side by side with their legs joined, reindexing is the relabelling of
the legs and summation is the closing of the last leg. Finite type is the hypothesis that the diagrams with `k` legs
lie on finitely many lines, at every `k` (the class tensors of Lemma 17.2).

`tables` (Lemma 17.14): these tables belong to one closed family on the numbers, whose members with `k` positions
lie on finitely many lines for every `k`, and any two nonzero entries of a member differ by a root of unity
(Lemma 12.1(a)).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Paper.Section17Steps

open Matrix SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Structure
open SymPlGH.Paper.StepsNumbering SymPlGH.Paper.LabelTables
open scoped Matrix Kronecker ComplexOrder

variable {σ : Type} [Fintype σ] [DecidableEq σ] (F : CodeFamily σ) (s : σ) (n : ℕ)

local notation "H" => (Fin (n + 2) → F.X s)
local notation "O" => F.regularProjection s n
local notation "m" => F.regularMul s n

theorem elemOf_add (U V : MapN F s n (Wire.unit F) (Wire.unit F)) :
    elemOf F s n (U + V) = elemOf F s n U + elemOf F s n V := by
  funext k; simp only [elemOf, Matrix.add_apply, add_mul, Finset.sum_add_distrib, Pi.add_apply]

theorem elemOf_smul (r : ℂ) (U : MapN F s n (Wire.unit F) (Wire.unit F)) :
    elemOf F s n (r • U) = r • elemOf F s n U := by
  funext k; simp only [elemOf, Matrix.smul_apply, smul_eq_mul, Pi.smul_apply, Finset.mul_sum, mul_assoc]

theorem table_add (e : H → ℂ) {k : ℕ} (D₁ D₂ : MapN F s n (Lpow F s k) (Wire.unit F)) (t : Fin k → Fin (n + 2)) :
    table s n e (D₁ + D₂) t = table s n e D₁ t + table s n e D₂ t := by
  simp only [table, Matrix.add_mul]
  rw [elemOf_add F s n, rhoZ_add]

theorem table_smul (e : H → ℂ) {k : ℕ} (r : ℂ) (D : MapN F s n (Lpow F s k) (Wire.unit F))
    (t : Fin k → Fin (n + 2)) : table s n e (r • D) t = r * table s n e D t := by
  simp only [table, Matrix.smul_mul]
  rw [elemOf_smul F s n, rhoZ_smul]

/-- The table as a linear map of the value of a diagram. -/
def tableRead (e : H → ℂ) (k : ℕ) :
    MapN F s n (Lpow F s k) (Wire.unit F) →ₗ[ℂ] ((Fin k → Fin (n + 2)) → ℂ) where
  toFun D t := table s n e D t
  map_add' D₁ D₂ := funext fun t => table_add F s n e D₁ D₂ t
  map_smul' r D := funext fun t => table_smul F s n e r D t

theorem table_lift_ones (e : H → ℂ) (he : BasePoint F s n e) (k : ℕ) (t : Fin k → Fin (n + 2)) :
    table s n e (O ⊗ₖ onesM F s k) t = 1 := by
  rw [toMap_lift F s n (A := Lpow F s k) (B := Wire.unit F), table_toMap]
  simp only [liftT, onesM_apply, one_smul]
  have e1 : ∀ v, prod F s n (legsT F s n k t v) (F.regularUnit s n) = legsT F s n k t v :=
    fun v => prod_unit F s n _ (legsT_inN F s n _ _ _)
  simp only [e1, sum_legsT]
  exact rhoZ_one F s n e he.1.1.1 (ne_of_gt (basePoint_dim_pos F s n e he))

variable {G₀ : ∀ A B : Wire F, Matrix B.Y A.Y ℂ → Prop}

/-- **The scheme of label tables of a class of diagrams with label legs** (Section 13.8): diagrams with `k` legs,
valued at the boundary `Lpow k`, of maps with the two properties of Lemma 17.13, closed under the row of ones,
relabelling the legs, two diagrams side by side and closing the last leg, read by their tables at the base point
`e`. -/
abbrev tableSchemeOf (full : Fintype.card (F.X s) = n + 2) (e : H → ℂ) (he : BasePoint F s n e)
    (Dg : ∀ k, MapN F s n (Lpow F s k) (Wire.unit F) → Prop) (hgood : ∀ k D, Dg k D → GoodMap F s n D)
    (hones : ∀ k, Dg k (O ⊗ₖ onesM F s k))
    (hrel : ∀ k l (D : MapN F s n (Lpow F s k) (Wire.unit F)) (index : Fin k → Fin l), Dg k D →
      Dg l (D * (O ⊗ₖ relabelM F s l k index)))
    (hsbs : ∀ a b (D : MapN F s n (Lpow F s a) (Wire.unit F)) (E : MapN F s n (Lpow F s b) (Wire.unit F)),
      Dg a D → Dg b E → Dg (b + a) (sbsM s n D E))
    (hclose : ∀ k (D : MapN F s n (Lpow F s (k + 1)) (Wire.unit F)), Dg (k + 1) D → Dg k (D * (O ⊗ₖ closeM F s k)))
    (hfin : ∀ k, (projectiveRay ℂ '' {T | Dg k T}).Finite) :
    LabelTableScheme (n + 2) where
  Diagram k := {D : MapN F s n (Lpow F s k) (Wire.unit F) // Dg k D}
  V k := MapN F s n (Lpow F s k) (Wire.unit F)
  value _ D := D.1
  read k := tableRead F s n e k
  finite k := by
    refine (hfin k).subset ?_
    rintro _ ⟨T, ⟨D, rfl⟩, rfl⟩
    exact ⟨D.1, D.2, rfl⟩
  empty k := ⟨⟨O ⊗ₖ onesM F s k, hones k⟩, funext fun t => table_lift_ones F s n e he k t⟩
  product := by
    intro k D E
    let idx : Fin (k + k) → Fin k := Fin.append (fun i => i) (fun i => i)
    refine ⟨⟨sbsM s n D.1 E.1 * (O ⊗ₖ relabelM F s k (k + k) idx),
      hrel _ _ _ idx (hsbs _ _ _ _ D.2 E.2)⟩, ?_⟩
    funext t
    obtain ⟨tS, ⟨hNS, -⟩, hSeq⟩ := hgood _ _ (hsbs _ _ _ _ D.2 E.2)
    show table s n e (sbsM s n D.1 E.1 * (O ⊗ₖ relabelM F s k (k + k) idx)) t =
      table s n e D.1 t * table s n e E.1 t
    rw [hSeq, table_transport F s n e tS (fun v => hNS () v) (transports_relabelM F s n full k (k + k) idx),
      ← hSeq, table_sbsG F s n full he (hgood _ _ D.2) (hgood _ _ E.2), mul_comm]
    congr 2 <;> funext i <;> simp only [Function.comp_apply, idx, Fin.append_left, Fin.append_right]
  relabel := by
    intro k l D index
    refine ⟨⟨D.1 * (O ⊗ₖ relabelM F s l k index), hrel _ _ _ index D.2⟩, ?_⟩
    funext t
    obtain ⟨tD, ⟨hND, -⟩, hDeq⟩ := hgood _ _ D.2
    show table s n e (D.1 * (O ⊗ₖ relabelM F s l k index)) t = table s n e D.1 (t ∘ index)
    rw [hDeq, table_transport F s n e tD (fun v => hND () v) (transports_relabelM F s n full l k index)]
  close := by
    intro k D
    refine ⟨⟨D.1 * (O ⊗ₖ closeM F s k), hclose _ _ D.2⟩, ?_⟩
    funext t
    obtain ⟨tD, ⟨hND, -⟩, hDeq⟩ := hgood _ _ D.2
    show table s n e (D.1 * (O ⊗ₖ closeM F s k)) t = ∑ c, table s n e D.1 (Fin.snoc t c)
    rw [hDeq, table_closeLast F s n full e tD (fun v => hND () v)]

/-- **The scheme of label tables of the diagrams with label legs** (Section 13.8): diagrams with `k` legs, valued at the
boundary `Lpow k`, read by their tables at the base point `e`. -/
abbrev tableScheme (full : Fintype.card (F.X s) = n + 2) (e : H → ℂ) (he : BasePoint F s n e)
    (hG₀ : ∀ A B f, G₀ A B f → CodeFamily.Carrier.Hom A.P B.P f)
    (hfin : ∀ k, (projectiveRay ℂ '' {T | Valued F s n G₀ (Lpow F s k) (Wire.unit F) T}).Finite) :
    LabelTableScheme (n + 2) :=
  tableSchemeOf F s n full e he (fun k D => Valued F s n G₀ (Lpow F s k) (Wire.unit F) D)
    (fun _ _ hD => built_good F s n full (valued_built F s n hG₀ hD))
    (fun k => Valued.lift _ (struct_onesM F s k))
    (fun k l _ index hD => Valued.comp (Valued.lift _ (struct_relabelM F s l k index)) hD)
    (fun _ _ _ _ hD hE => valued_sbs F s n hD hE)
    (fun k _ hD => Valued.comp (Valued.lift _ (struct_closeM F s k)) hD) hfin

/-- Ratios that lie in one finite set and are closed under powers are roots of unity. -/
theorem root_of_unity_of_pow_mem {K : Type} [Field K] (R : Finset K) {ρ : K} (hρ : ρ ≠ 0)
    (h : ∀ j : ℕ, ρ ^ j ∈ R) : ∃ j : ℕ, 0 < j ∧ ρ ^ j = 1 := by
  have : ¬ Function.Injective (fun j : ℕ => (⟨ρ ^ j, h j⟩ : R)) := fun hinj =>
    (Set.infinite_univ (α := ℕ)) (Set.Finite.of_finite_image (Set.toFinite _) hinj.injOn)
  obtain ⟨i, j, hij, hne⟩ : ∃ i j, (⟨ρ ^ i, h i⟩ : R) = ⟨ρ ^ j, h j⟩ ∧ i ≠ j := by
    by_contra hc
    push_neg at hc
    exact this fun i j e => hc i j e
  have e : ρ ^ i = ρ ^ j := congrArg Subtype.val hij
  rcases Nat.lt_or_gt_of_ne hne with hlt | hlt
  · refine ⟨j - i, Nat.sub_pos_of_lt hlt, ?_⟩
    have : ρ ^ j = ρ ^ i * ρ ^ (j - i) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [this] at e
    exact (mul_eq_left₀ (pow_ne_zero _ hρ)).mp e.symm
  · refine ⟨i - j, Nat.sub_pos_of_lt hlt, ?_⟩
    have : ρ ^ i = ρ ^ j * ρ ^ (i - j) := by rw [← pow_add, Nat.add_sub_cancel' hlt.le]
    rw [this] at e
    exact (mul_eq_left₀ (pow_ne_zero _ hρ)).mp e

/-- **Lemma 17.14 (tables).** Let the diagrams of structural maps with `k` label legs on the label wire of the grades
lie on finitely many lines, for every `k` (finite type, through the class tensors of Lemma 17.2), and let `e` be a
base point. The tables at `e` of these diagrams, for all `k`, belong to one closed family on the numbers (the
tables with values in the number field `K`, through `κ`); its members with `k` positions lie on finitely many lines,
for every `k`; and any two nonzero entries of a member differ by a root of unity. -/
theorem tables (full : Fintype.card (F.X s) = n + 2) (e : H → ℂ) (he : BasePoint F s n e)
    (hG₀ : ∀ A B f, G₀ A B f → CodeFamily.Carrier.Hom A.P B.P f)
    (hfin : ∀ k, (projectiveRay ℂ '' {T | Valued F s n G₀ (Lpow F s k) (Wire.unit F) T}).Finite)
    (P : SymPlGH.Statement.Presentation (n + 2)) (κ : P.K →+* ℂ) :
    (∀ (k : ℕ) (D : MapN F s n (Lpow F s k) (Wire.unit F)), Valued F s n G₀ _ _ D →
      ∀ f : (Fin k → Fin (n + 2)) → P.K, (∀ t, κ (f t) = table s n e D t) →
        f ∈ ((tableScheme F s n full e he hG₀ hfin).family P κ).functions k) ∧
    (∀ k, (projectiveRay P.K '' ((tableScheme F s n full e he hG₀ hfin).family P κ).functions k).Finite) ∧
    (∀ (k : ℕ) (f : (Fin k → Fin (n + 2)) → P.K), f ∈ ((tableScheme F s n full e he hG₀ hfin).family P κ).functions k →
      ∀ a b, f a ≠ 0 → f b ≠ 0 → ∃ j : ℕ, 0 < j ∧ (f b / f a) ^ j = 1) := by
  set S := tableScheme F s n full e he hG₀ hfin
  refine ⟨fun k D hD f hf => (S.mem_family_iff P κ k f).mpr ⟨⟨D, hD⟩, hf⟩,
    fun k => S.family_rays_finite P κ k, fun k f hf a b ha hb => ?_⟩
  obtain ⟨R, hR⟩ := SymPlGH.Evaluation.Summation.exists_finite_ratios (S.family P κ)
    (S.family_rays_finite P κ ((n + 2) * (n + 2)))
  have pow_mem : ∀ j : ℕ, (fun x => f x ^ j) ∈ (S.family P κ).functions k := by
    intro j
    induction j with
    | zero => simpa using (S.family P κ).one k
    | succ j ih => simpa [pow_succ] using (S.family P κ).mul ih hf
  refine root_of_unity_of_pow_mem R (div_ne_zero hb ha) fun j => ?_
  have := hR k _ (pow_mem j) a b (pow_ne_zero _ ha)
  simpa [div_pow] using this

end SymPlGH.Paper.Section17Steps
