module

public import SymPlGH.Hardness.Ordinary.ResidualOCodeInstance
public import SymPlGH.Decision.Spaces.Pair.EmbeddedTuples

/-!
# The crossing test without positive semidefiniteness (Lemma 32.5)

Lemma 32.5 of the paper with its clause for a matrix `Y` that is not assumed positive
semidefinite: if the problem is not #P-hard and the quotient wire of `ann(X)` has a crossing,
then for every insertable symmetric `Y` with nonnegative entries, every component of the matrix
`A(k, l) = ∑_{a ∈ k} ∑_{a' ∈ l} Y(a, a')` on the parts of `ann(X)` whose support is not
bipartite has rank at most one; and if `Y` is positive semidefinite, every component of `A` has
rank at most one (`o_code_test_statement`).

* `isBipartite_map_iff`, `rank_principal_map`: the support components, their bipartiteness and
  the rank of their principal blocks are kept by an injective map of fields.
* `bipartiteOrRankOne_of_atoms`: the dichotomy for graphs on all graphs, at a level, without
  the hypothesis on the diagonal.
* `crossingTest_nonPSD`: **Lemma 32.5, the clause for `Y` not positive semidefinite**.
* `crossingTest`: **Lemma 32.5**, both clauses.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.CrossingTestNonPSD

open SymPlGH.Cable SymPlGH.Drawn SymPlGH.TwoSorted SymPlGH.Real SymPlGH.Core SymPlGH.Statement
open SymPlGH.Hardness.Ordinary SymPlGH.Hardness.Ordinary.Outer SymPlGH.Problem.GraphMatrix
open scoped BigOperators ComplexConjugate Classical

section Map

variable {K L : Type} [Field K] [Field L]

theorem symmetricSupportComponent_map (f : K →+* L) (hf : Function.Injective f) {d : ℕ}
    (B : Fin d → Fin d → K) (root : Fin d) :
    symmetricSupportComponent (fun i j => f (B i j)) root = symmetricSupportComponent B root := by
  have hadj : SymmetricSupportAdj (fun i j => f (B i j)) = SymmetricSupportAdj B := by
    funext i j
    simp only [SymmetricSupportAdj, ne_eq, map_eq_zero_iff f hf]
  simp only [symmetricSupportComponent, hadj]

/-- Bipartiteness of a support component is kept by an injective map of fields. -/
theorem isBipartite_map_iff (f : K →+* L) (hf : Function.Injective f) {d : ℕ}
    (B : Fin d → Fin d → K) (root : Fin d) :
    IsBipartiteSymmetricSupportComponent (fun i j => f (B i j)) root ↔
      IsBipartiteSymmetricSupportComponent B root := by
  unfold IsBipartiteSymmetricSupportComponent
  rw [symmetricSupportComponent_map f hf]
  simp only [ne_eq, map_eq_zero_iff f hf]

/-- The rank of the principal block of a support component is kept by an injective map of
fields. -/
theorem rank_principal_map (f : K →+* L) (hf : Function.Injective f) {d : ℕ}
    (B : Fin d → Fin d → K) (root : Fin d) :
    (symmetricPrincipalSupportMatrix (fun i j => f (B i j)) root).rank =
      (symmetricPrincipalSupportMatrix B root).rank := by
  have hS := symmetricSupportComponent_map f hf B root
  have e : symmetricPrincipalSupportMatrix (fun i j => f (B i j)) root =
      ((symmetricPrincipalSupportMatrix B root).map f).submatrix (Equiv.subtypeEquivProp (funext fun _ => by rw [hS]))
        (Equiv.subtypeEquivProp (funext fun _ => by rw [hS])) := by
    ext i j
    rfl
  rw [e, Matrix.rank_submatrix, SymPlGH.Decision.GroupBound.matrix_rank_map_eq]

end Map

section Builder

variable {ι : Type} [Fintype ι] [DecidableEq ι] {H : Matrix ι ι ℂ} (hH : H.IsHadamard) (X : Setoid ι)

open SymPlGH.Hardness.Ordinary.Quotient in
/-- **The crossed test of width two from drawn atoms, without the hypothesis on the diagonal.**
Under the hypotheses of `Outer.rankOne_of_atoms`, every component of the support of each
`NB_β` is bipartite or its principal block has rank at most one. -/
theorem bipartiteOrRankOne_of_atoms {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    (hsym : ∀ i j, H i j = H j i) (Av : Matrix ι ι ℝ → Prop) (access : LevelAccess host H Av)
    (a e : ℕ) (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (sat : a * e = Fintype.card ι)
    (avX : Av (matrixClassAverage X)) (avE : Av (matrixClassAverage (hadamardColumnDual H hH X)))
    (avXa : Av ((a : ℝ) • matrixClassAverage X))
    (avEe : Av ((e : ℝ) • matrixClassAverage (hadamardColumnDual H hH X)))
    {nT : ℕ} (Ts : Fin nT → Matrix ι ι ℝ) (avT : ∀ i, Av (Ts i))
    (crossAtom : ∀ {b : ℕ}, LabelKit b nT → Gadget b 8)
    (crossValue : ∀ {b : ℕ} {K : Type} [Field K] (ce : K →+* ℂ) (M : Fin b → Matrix ι ι K)
      (k : LabelKit b nT), k.Reads ce H X (hadamardColumnDual H hH X) Ts M → ∀ y : Fin 8 → ι,
        ce ((crossAtom k).value M y) =
          if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
            (hadamardColumnDual H hH X).r (y 0) (y 4) ∧ (hadamardColumnDual H hH X).r (y 2) (y 6)
          then 1 else 0)
    (crossLinked : ∀ {b : ℕ} (k : LabelKit b nT), Linked (crossAtom k))
    (crossTallied : ∀ {b : ℕ} (k : LabelKit b nT) (charge : Fin b → ℤ), k.Charged charge →
      Tallied (crossAtom k) charge (fun _ => 0))
    (NB : Quotient X → Fin (setoidCount (hadamardColumnDual H hH X)) →
      Fin (setoidCount (hadamardColumnDual H hH X)) → ℝ)
    (seedAtom : ∀ {b : ℕ}, LabelKit b nT → Gadget b 8)
    (seedValue : ∀ {b : ℕ} {K : Type} [Field K] (ce : K →+* ℂ) (M : Fin b → Matrix ι ι K)
      (k : LabelKit b nT), k.Reads ce H X (hadamardColumnDual H hH X) Ts M → ∀ y : Fin 8 → ι,
        ce ((seedAtom k).value M y) =
          if X.r (y 1) (y 3) ∧ X.r (y 3) (y 5) ∧ X.r (y 5) (y 7) ∧
            (hadamardColumnDual H hH X).r (y 0) (y 6) ∧ (hadamardColumnDual H hH X).r (y 2) (y 4)
          then ((NB (Quotient.mk X (y 1)) (setoidIndex _ (y 0)) (setoidIndex _ (y 2)) : ℝ) : ℂ) else 0)
    (seedLinked : ∀ {b : ℕ} (k : LabelKit b nT), Linked (seedAtom k))
    (seedTallied : ∀ {b : ℕ} (k : LabelKit b nT) (charge : Fin b → ℤ), k.Charged charge →
      Tallied (seedAtom k) charge (fun _ => 0))
    (symm : ∀ β i j, NB β i j = NB β j i) (nonneg : ∀ β i j, 0 ≤ NB β i j) :
    ∀ β root, IsBipartiteSymmetricSupportComponent (NB β) root ∨
      (symmetricPrincipalSupportMatrix (NB β) root).rank ≤ 1 := by
  intro β
  induction β using Quotient.inductionOn with
  | h c₀ =>
  intro root
  have ha : a ≠ 0 := width_ne_zero X a wX c₀
  have he : e ≠ 0 := width_ne_zero _ e wE c₀
  obtain ⟨F, b, M, charge, k, acc, reads, chg⟩ :=
    exists_labelKit host H hH Av access X a e wX wE ha he avX avE avXa avEe Ts avT
  have rX : ∀ u, X.r u u := X.refl
  have rE : ∀ u, (hadamardColumnDual H hH X).r u u := (hadamardColumnDual H hH X).refl
  have readRep : ∀ γ k₁ k₂, F.complexEmbedding ((seedAtom k).value M
      (seedPins X (hadamardColumnDual H hH X) γ k₁ k₂)) = ((NB γ k₁ k₂ : ℝ) : ℂ) := by
    intro γ k₁ k₂
    rw [seedValue F.complexEmbedding M k reads]
    simp only [seedPins, Matrix.cons_val, Fin.isValue, rX, rE, and_self, ite_true, Quotient.out_eq,
      setoidIndex_setoidRep]
  let NBK : Quotient X → Fin (setoidCount (hadamardColumnDual H hH X)) →
      Fin (setoidCount (hadamardColumnDual H hH X)) → realSubfield F := fun γ k₁ k₂ =>
    ⟨(seedAtom k).value M (seedPins X (hadamardColumnDual H hH X) γ k₁ k₂), by
      show (F.complexEmbedding _).im = 0
      rw [readRep]; simp⟩
  have hK : ∀ γ k₁ k₂, F.complexEmbedding (NBK γ k₁ k₂ : F.K) = ((NB γ k₁ k₂ : ℝ) : ℂ) := readRep
  have realK : ∀ γ k₁ k₂, realize F (NBK γ k₁ k₂) = NB γ k₁ k₂ := by
    intro γ k₁ k₂
    apply Complex.ofReal_injective
    rw [realize_complex]
    exact hK γ k₁ k₂
  have zeroK : ∀ γ k₁ k₂, NBK γ k₁ k₂ = 0 ↔ NB γ k₁ k₂ = 0 := by
    intro γ k₁ k₂
    rw [← realK, ← map_zero (realize F), (realize_injective F).eq_iff]
  let fam := atomFamily NBK
  let β₀ : Quotient X := Quotient.mk X c₀
  let P := realPresentation F (fam.at β₀)
  let L := familyLiftedPresentation P fam (outerClass (hadamardColumnDual H hH X)) (a * e) (Quotient.mk X)
    (fun x => pairColour ι x 0) β₀
  let κ'' : Fin (Fintype.card (blockColours X c₀)) → Fin (setoidCount (hadamardColumnDual H hH X)) :=
    fun y => outerClass (hadamardColumnDual H hH X) (blockEquiv X c₀ y).val
  let ιP : L.K →+* F.K := realInclusion F (fam.at β₀)
  have hmatch : restrictPresentation L (Quotient.mk X) (fun x => pairColour ι x 0) β₀ (blockEquiv X c₀) =
      pullbackPresentation P κ'' (a * e) :=
    restrictPresentation_familyLifted P fam rfl (outerClass (hadamardColumnDual H hH X)) (a * e)
      (Quotient.mk X) (fun x => pairColour ι x 0) (blockEquiv X c₀)
  have blockLocal := familyLifted_blockLocal P fam (outerClass (hadamardColumnDual H hH X)) (a * e)
    (pairColour ι) (Quotient.mk X) β₀
  have fib : ∀ j', Fintype.card {i' // κ'' i' = j'} = a * e :=
    fun j' => card_outerClass_fibre X _ a e wX wE c₀ j'
  have hw : ((a * e : ℕ) : P.K) ≠ 0 := by
    show ((a * e : ℕ) : realSubfield F) ≠ 0
    exact_mod_cast Nat.mul_ne_zero ha he
  have hbt : ∀ u v, M k.indX u v = if Quotient.mk X u = Quotient.mk X v then 1 else 0 := by
    intro u v
    apply F.complexEmbedding.injective
    rw [reads.indX]
    by_cases huv : X.r u v
    · have hq : Quotient.mk X u = Quotient.mk X v := Quotient.sound huv
      simp [huv, hq]
    · have hq : Quotient.mk X u ≠ Quotient.mk X v := fun h => huv (Quotient.exact h)
      simp [huv, hq]
  -- the left atom
  have hnL : ∀ i', (L.palette.left.get i').arity * 2 = 4 := by
    intro i'
    rcases i' with ⟨_ | n, hn⟩
    · rfl
    · exact absurd hn (show ¬ (n + 1 < 1) by omega)
  have hvL : ∀ i' x, ιP ((L.palette.left.get i').table x) = (eqGadget k.hp k.hm k.hm k.avX k.avE).value M
      (fun q => strandPins (pairColour ι) false x (Fin.cast (hnL i').symm q)) := by
    intro i' x
    rcases i' with ⟨_ | n, hn⟩
    swap
    · exact absurd hn (show ¬ (n + 1 < 1) by omega)
    · have h := eq_match hH X F hsym a e wX wE sat Ts M k reads β₀ x
      rw [← leftPins_eq x rfl] at h
      exact h
  let drawLeft : ∀ i', CableDrawing 2 ιP M (pairColour ι) false (L.palette.left.get i') := fun i' =>
    (eqGadget k.hp k.hm k.hm k.avX k.avE).toCable false _ (hnL i') (hvL i')
  -- the right atoms
  let gR : Fin L.palette.right.length → Gadget b 8 := fun i' => if i'.val = 0 then crossAtom k else seedAtom k
  have hnR : ∀ i', (L.palette.right.get i').arity * 2 = 8 := by
    intro i'
    rcases i' with ⟨_ | _ | n, hn⟩
    · rfl
    · rfl
    · exact absurd hn (show ¬ (n + 2 < 2) by omega)
  have hvR : ∀ i' x, ιP ((L.palette.right.get i').table x) = (gR i').value M
      (fun q => strandPins (pairColour ι) true x (Fin.cast (hnR i').symm q)) := by
    intro i' x
    rcases i' with ⟨_ | _ | n, hn⟩
    · have h := cross_match hH X F M (crossAtom k) (crossValue F.complexEmbedding M k reads) β₀ x
      rw [← rightPins_eq x rfl] at h
      exact h
    · have h := seed_match hH X F M (seedAtom k) NB (seedValue F.complexEmbedding M k reads) NBK hK β₀ x
      rw [← rightPins_eq x rfl] at h
      exact h
    · exact absurd hn (show ¬ (n + 2 < 2) by omega)
  let drawRight : ∀ i', CableDrawing 2 ιP M (pairColour ι) true (L.palette.right.get i') := fun i' =>
    (gR i').toCable true _ (hnR i') (hvR i')
  have linkedR : ∀ i', Linked (gR i') := fun i' => by
    show Linked (if i'.val = 0 then crossAtom k else seedAtom k)
    split_ifs
    · exact crossLinked k
    · exact seedLinked k
  have talliedR : ∀ i', Tallied (gR i') charge (fun _ => -charge k.one) := fun i' => by
    show Tallied (if i'.val = 0 then crossAtom k else seedAtom k) charge _
    rw [chg.one, neg_zero]
    split_ifs
    · exact crossTallied k charge chg
    · exact seedTallied k charge chg
  have connL : ∀ i', DrawingConn (drawLeft i').graph := fun i' =>
    toCable_conn _ _ _ _ _ (drawingConn_of_linked _ (eqGadget_linked _ _ _ _ _))
  have connR : ∀ i', DrawingConn (drawRight i').graph := fun i' =>
    toCable_conn _ _ _ _ _ (drawingConn_of_linked _ (linkedR i'))
  have balL : ∀ i', (drawLeft i').Balanced charge (charge k.one) := fun i' =>
    toCable_balanced _ _ _ _ _ charge _
      ((eqGadget_tallied charge _ _ _ _ _ (by rw [chg.hp, chg.hm]; norm_num)
        (by rw [chg.hp, chg.hm]; norm_num) chg.avX chg.avE).congr charge (by funext p; rw [chg.one]; rfl))
  have balR : ∀ i', (drawRight i').Balanced charge (charge k.one) := fun i' =>
    toCable_balanced _ _ _ _ _ charge _ (talliedR i')
  have acc' := atomPaletteAccess_of_cableLift' host L P (pairColour ι) (Quotient.mk X) β₀
    (blockEquiv X c₀) κ'' (a * e) M charge ιP drawLeft drawRight fib hw hmatch blockLocal acc
    (realRecode F (fam.at β₀)) (realRecode_run F (fam.at β₀)) k.one k.indX k.one
    (by ext u v; rw [reads.one]; by_cases huv : u = v <;> simp [huv, Matrix.one_apply])
    (fun u v => by
      rw [hbt]
      by_cases hq : Quotient.mk X u = Quotient.mk X v <;> simp [hq]) chg.indX
    (fun u v => by rw [reads.one]; by_cases huv : u = v <;> simp [huv]) chg.one
    connL connR balL balR c₀ rfl
  have test := SymPlGH.Hardness.Ordinary.crossedTest host nonhard P acc' (NBK β₀)
    (Routing.routingOfSignatures (NBK β₀) ⟨0, show 0 < 2 by norm_num⟩ rfl (fun _ => rfl)
      ⟨1, show 1 < 2 by norm_num⟩ rfl (fun _ => rfl) ⟨0, show 0 < 1 by norm_num⟩ rfl (fun _ => rfl))
    (realize F) (realize_injective F)
    (fun i' j' => (realize_injective F) (by rw [realK, realK, symm]))
    (fun i' j' => le_of_le_of_eq (nonneg _ _ _) (realK β₀ i' j').symm) root
  have hNB : NB β₀ = fun i j => realize F (NBK β₀ i j) := by
    funext i j; exact (realK β₀ i j).symm
  change IsBipartiteSymmetricSupportComponent (NB β₀) root ∨
    (symmetricPrincipalSupportMatrix (NB β₀) root).rank ≤ 1
  rw [hNB, isBipartite_map_iff (realize F) (realize_injective F),
    rank_principal_map (realize F) (realize_injective F)]
  exact test

end Builder

/-- The matrix `A(k, l) = ∑_{a ∈ k} ∑_{a' ∈ l} Y(a, a')` on the parts of a partition `E`,
indexed by the representatives of the parts. -/
def partSums {ι : Type} [Fintype ι] [DecidableEq ι] (E : Setoid ι) (Y : Matrix ι ι ℝ) :
    Fin (setoidCount E) → Fin (setoidCount E) → ℝ :=
  fun k l => outerSumR E Y (setoidRep E k) (setoidRep E l)

/-- **Lemma 32.5, the clause for `Y` not assumed positive semidefinite.** If the problem of the
host is not #P-hard and the quotient wire of `ann(X)` has a crossing (`X` saturated and refining
its annihilator, with the averages of the two partitions insertable), then for every insertable
symmetric `Y` with nonnegative entries, every component of `A` whose support is not bipartite
has rank at most one. -/
theorem crossingTest_nonPSD {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHadamard)
    (hsym : ∀ i j, H i j = H j i) (Av : Matrix ι ι ℝ → Prop) (access : LevelAccess host H Av)
    (X : Setoid ι) (a e : ℕ) (Y : Matrix ι ι ℝ) (avX : Av (matrixClassAverage X))
    (avE : Av (matrixClassAverage (hadamardColumnDual H hH X)))
    (avXa : Av ((a : ℝ) • matrixClassAverage X))
    (avEe : Av ((e : ℝ) • matrixClassAverage (hadamardColumnDual H hH X)))
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (sat : a * e = Fintype.card ι) (incl : X ≤ hadamardColumnDual H hH X)
    (avY : Av Y) (symmY : Y.IsSymm) (nnY : ∀ u v, 0 ≤ Y u v)
    (root : Fin (setoidCount (hadamardColumnDual H hH X)))
    (nonbip : ¬ IsBipartiteSymmetricSupportComponent
      (partSums (hadamardColumnDual H hH X) Y) root) :
    (symmetricPrincipalSupportMatrix (partSums (hadamardColumnDual H hH X) Y) root).rank ≤ 1 := by
  let E := hadamardColumnDual H hH X
  let NB : Quotient X → Fin (setoidCount E) → Fin (setoidCount E) → ℝ :=
    fun _ k₁ k₂ => outerSumR E Y (setoidRep E k₁) (setoidRep E k₂)
  have toRep : ∀ u v, outerSumR E Y u v =
      NB (Quotient.mk X u) (setoidIndex E u) (setoidIndex E v) :=
    fun u v => outerSumR_congr E Y (setoidRep_rel E u) (setoidRep_rel E v)
  have key := bipartiteOrRankOne_of_atoms hH X host nonhard hsym Av access a e wX wE sat avX avE
    avXa avEe (nT := 1) ![Y] (fun i => by fin_cases i; exact avY)
    (fun k => crossAtom k)
    (fun ce M k reads y => crossAtom_value hH X ce hsym a e wX wE sat incl ![Y] M k reads y)
    (fun k => crossAtom_linked k) (fun k charge chg => crossAtom_tallied k charge chg)
    NB (fun k => seedAtom k)
    (fun ce M k reads y => by
      rw [seedAtom_value hH X ce hsym a e wX wE sat ![Y] M k reads y]
      have : outerSum E (firstC ![Y]) (y 0) (y 2) =
          ((NB (Quotient.mk X (y 1)) (setoidIndex E (y 0)) (setoidIndex E (y 2)) : ℝ) : ℂ) := by
        rw [← toRep]
        exact outerSum_ofReal E Y (y 0) (y 2)
      rw [this])
    (fun k => seedAtom_linked k) (fun k charge chg => seedAtom_tallied k charge chg)
    (fun _ k₁ k₂ => outerSumR_symm E symmY _ _) (fun _ k₁ k₂ => outerSumR_nonneg E nnY _ _)
  rcases key (Quotient.mk X (setoidRep E root)) root with hb | hr
  · exact absurd hb nonbip
  · exact hr

/-- **Lemma 32.5 (the crossing test).** Under the hypotheses of `crossingTest_nonPSD`: every
component of `A` whose support is not bipartite has rank at most one; and if `Y` is positive
semidefinite, every component of `A` has rank at most one, that is,
`A(k, l)² = A(k, k) A(l, l)` at every nonzero entry of `A`. -/
theorem crossingTest {h : ℕ} (host : SymPlGH.GHStatement.Presentation h)
    (nonhard : ¬ SymPlGH.GHStatement.IsTuringHard host)
    {ι : Type} [Fintype ι] [DecidableEq ι] (H : Matrix ι ι ℂ) (hH : H.IsHadamard)
    (hsym : ∀ i j, H i j = H j i) (Av : Matrix ι ι ℝ → Prop) (access : LevelAccess host H Av)
    (X : Setoid ι) (a e : ℕ) (Y : Matrix ι ι ℝ) (avX : Av (matrixClassAverage X))
    (avE : Av (matrixClassAverage (hadamardColumnDual H hH X)))
    (avXa : Av ((a : ℝ) • matrixClassAverage X))
    (avEe : Av ((e : ℝ) • matrixClassAverage (hadamardColumnDual H hH X)))
    (wX : ClassAverageWidth X a) (wE : ClassAverageWidth (hadamardColumnDual H hH X) e)
    (sat : a * e = Fintype.card ι) (incl : X ≤ hadamardColumnDual H hH X)
    (avY : Av Y) (symmY : Y.IsSymm) (nnY : ∀ u v, 0 ≤ Y u v) :
    (∀ root, ¬ IsBipartiteSymmetricSupportComponent (partSums (hadamardColumnDual H hH X) Y) root →
      (symmetricPrincipalSupportMatrix (partSums (hadamardColumnDual H hH X) Y) root).rank ≤ 1) ∧
    (Y.PosSemidef → ∀ z z', outerSumR (hadamardColumnDual H hH X) Y z z' ≠ 0 →
      outerSumR (hadamardColumnDual H hH X) Y z z' * outerSumR (hadamardColumnDual H hH X) Y z' z =
        outerSumR (hadamardColumnDual H hH X) Y z z *
          outerSumR (hadamardColumnDual H hH X) Y z' z') :=
  ⟨fun root nonbip => crossingTest_nonPSD host nonhard H hH hsym Av access X a e Y avX avE avXa avEe
      wX wE sat incl avY symmY nnY root nonbip,
    fun psd => o_code_test_statement host nonhard H hH hsym Av access X a e Y avX avE avXa avEe wX wE
      sat incl avY symmY psd nnY⟩

end SymPlGH.Paper.CrossingTestNonPSD
