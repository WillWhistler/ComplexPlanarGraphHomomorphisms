module

public import SymPlGH.Paper.FiniteType.ZeroFree
public import SymPlGH.Paper.FiniteType.ZeroFreeGate
public import SymPlGH.Paper.Statement.SheetTest

/-!
# Finite type of a zero-free matrix is decidable

A zero-free symmetric algebraic matrix has finite type exactly when it is a
scalar multiple of a Hadamard lift of finite type (`zeroFree_frt_iff`). The
decision reads the code of the whole matrix as one ordinary sheet code. The
admissibility test of the sheet stage accepts it exactly when the matrix is
an ordinary periodic lift (`gate_sound`, `gate_of_denotes_ordinaryLift`),
and the finite raw type test of the decision procedure (Theorem 45.2)
then decides finite raw type of that sheet.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Paper.FiniteType

open PlanarCounting.Statement SymPlGH.GHStatement SymPlGH.Decision SymPlGH.Assembly
  SymPlGH.FiniteType
open SymPlGH.Decision.RealTest SymPlGH.Decision.Run SymPlGH.Paper

/-- Two edges denoted by one code have the same finite raw type, when the
first is ordinary. -/
theorem frt_of_denotes_same {c : SheetCode} {T : EdgeProblem} {n : ℕ} {Q : Presentation n}
    (hT : Denotes c T) (hQ : Denotes c (.ordinary Q)) (finite : T.FRT) :
    (EdgeProblem.ordinary Q).FRT := by
  obtain ⟨oT, rT, cT, L1, hL1, e1⟩ := hT
  obtain ⟨oQ, rQ, cQ, L2, hL2, e2⟩ := hQ
  obtain rfl := forall₂_describes_unique hL1 hL2
  cases T with
  | sorted F B =>
    exact absurd (oT.symm.trans oQ) (by simp [EdgeProblem.isOrdinary])
  | ordinary P2 =>
    change c.rows = _ at rT
    change c.rows = n at rQ
    have hn := rT.symm.trans rQ
    subst hn
    have hent : ∀ x y, P2.field.complexEmbedding (P2.interaction.table x y) =
        Q.field.complexEmbedding (Q.interaction.table x y) := fun x y =>
      ((e1 x y).2).trans ((e2 x y).2).symm
    change OrdinaryFRT (Matrix.of P2.interaction.table) at finite
    change OrdinaryFRT (Matrix.of Q.interaction.table)
    rw [← ordinaryFRT_map_iff _ Q.field.complexEmbedding]
    rw [← ordinaryFRT_map_iff _ P2.field.complexEmbedding] at finite
    have : (Matrix.of Q.interaction.table).map Q.field.complexEmbedding =
        (Matrix.of P2.interaction.table).map P2.field.complexEmbedding := by
      ext x y
      exact (hent x y).symm
    rw [this]
    exact finite

/-- Finite raw type is unchanged by a renumbering of the colours. -/
theorem ordinaryFRT_reindex {C D K : Type} [Fintype C] [Fintype D] [Field K] (M : Matrix C C K)
    (e : D ≃ C) : OrdinaryFRT (M.submatrix e e) ↔ OrdinaryFRT M := by
  have closed : ∀ {X Y : Type} [Fintype X] [Fintype Y] (N : Matrix X X K) (f : Y ≃ X),
      ∀ x y, N x y ≠ 0 → (x ∈ Set.range f ↔ y ∈ Set.range f) := fun N f x y _ =>
    ⟨fun _ => ⟨f.symm y, f.apply_symm_apply y⟩, fun _ => ⟨f.symm x, f.apply_symm_apply x⟩⟩
  constructor
  · intro h
    have := submatrix_frt (M.submatrix e e) e.symm e.symm.injective (closed _ e.symm) h
    simpa using this
  · exact submatrix_frt M e e.injective (closed M e)

/-- Over a subsingleton index type all nonzero arrays are proportional, so
any set of arrays lies on at most two rays. -/
theorem finite_projectiveRay_of_subsingleton {ι K : Type} [Subsingleton ι] [Field K]
    (S : Set (ι → K)) :
    (projectiveRay K '' S).Finite := by
  refine (Set.toFinite {projectiveRay K (0 : ι → K), projectiveRay K (fun _ => (1 : K))}).subset ?_
  rintro r ⟨f, -, rfl⟩
  by_cases h : f = 0
  · rw [h]; exact Or.inl rfl
  · obtain ⟨i, hi⟩ := Function.ne_iff.mp h
    have hf : f = f i • (fun _ => (1 : K)) := by
      funext j
      rw [Subsingleton.elim j i]
      simp
    refine Or.inr ?_
    rw [hf]
    exact Submodule.span_singleton_smul_eq (IsUnit.mk0 _ hi) _

/-- A matrix on no colours has finite raw type. -/
theorem ordinaryFRT_of_empty {K : Type} [Field K] (M : Matrix (Fin 0) (Fin 0) K) :
    OrdinaryFRT M := by
  rw [ordinaryFRT_iff_distinct]
  intro m
  exact finite_projectiveRay_of_subsingleton _

/-- **Finite type of a zero-free matrix is decidable.** One computable
function on the finite descriptions of matrices decides, at every exact
presentation of a zero-free symmetric algebraic matrix, whether the matrix
has finite type. -/
theorem zeroFree_frt_decidable : ∃ decide : MatrixCode → Bool, Computable decide ∧
    ∀ {q : ℕ} (P : Presentation q), (∀ i j, P.interaction.table i j ≠ 0) →
      (decide (matrixCode P) = true ↔ OrdinaryFRT (Matrix.of P.interaction.table)) := by
  obtain ⟨test, htc, htest⟩ := exists_sheetTest
  refine ⟨fun code => (codeRows code == 0) ||
    (Sheet.gate (wholeCode code) && test (wholeCode code)),
    ?_, ?_⟩
  · exact Primrec.or.to_comp.comp
      ((Primrec.beq.comp Primrec.id (Primrec.const 0)).to_comp.comp codeRows_computable)
      (Primrec.and.to_comp.comp (Sheet.Prog.gate_computable.comp wholeCode_computable)
        (htc.comp wholeCode_computable))
  intro q P zf
  have hrows := codeRows_matrixCode P
  by_cases hq0 : q = 0
  · subst hq0
    simp only [hrows, beq_self_eq_true, Bool.true_or, true_iff]
    exact ordinaryFRT_of_empty _
  have hq : 0 < q := Nat.pos_of_ne_zero hq0
  have hne : (codeRows (matrixCode P) == 0) = false := by
    rw [hrows]
    exact beq_false_of_ne hq0
  simp only [hne, Bool.false_or]
  have hb : ∀ i ∈ (wholeBlock (matrixCode P)).2.1, i < q := fun i hi => by
    have : i < codeRows (matrixCode P) := List.mem_range.mp hi
    omega
  have hD := denotes_blockCode P (wholeBlock (matrixCode P)) hb hb (fun _ => rfl)
  let Q := listPres (selected P) (List.range (codeRows (matrixCode P)))
  change Denotes (wholeCode (matrixCode P)) (.ordinary Q) at hD
  have hlen : (List.range (codeRows (matrixCode P))).length = q := by
    rw [List.length_range, hrows]
  let e : Fin (List.range (codeRows (matrixCode P))).length ≃ Fin q := finCongr hlen
  have htab : Matrix.of Q.interaction.table = (Matrix.of P.interaction.table).submatrix e e := by
    ext a b
    change tab (selected P) ((List.range _).getD a 0) ((List.range _).getD b 0) = _
    rw [List.getD_eq_getElem _ _ a.isLt, List.getD_eq_getElem _ _ b.isLt, List.getElem_range,
      List.getElem_range]
    exact tab_fin (selected P) (e a) (e b)
  have hfrt : OrdinaryFRT (Matrix.of Q.interaction.table) ↔
    OrdinaryFRT (Matrix.of P.interaction.table) := by
    rw [htab]
    exact ordinaryFRT_reindex _ e
  constructor
  · intro h
    rw [Bool.and_eq_true] at h
    obtain ⟨T, hDT, hT⟩ := Sheet.gate_sound h.1
    exact hfrt.mp (frt_of_denotes_same hDT hD ((htest _ T hDT hT).mp h.2))
  · intro h
    have hQ := hfrt.mpr h
    let N : Matrix (Fin (List.range (codeRows (matrixCode P))).length)
        (Fin (List.range (codeRows (matrixCode P))).length) ℂ :=
      (Matrix.of Q.interaction.table).map Q.field.complexEmbedding
    have hsymm : N.IsSymm := by
      ext i j
      exact congrArg Q.field.complexEmbedding (Q.interaction.symmetric j i)
    have zfN : ∀ i j, N i j ≠ 0 := fun i j h0 => zf (e i) (e j) (by
      have h1 : Q.interaction.table i j = 0 := (map_eq_zero Q.field.complexEmbedding).mp h0
      have h2 := congrFun (congrFun htab i) j
      exact h2.symm.trans h1)
    obtain ⟨L⟩ := ordinaryLift_of_zeroFree normalFormLemma (by omega) N hsymm zfN
      ((ordinaryFRT_map_iff _ _).mpr hQ)
    rw [Bool.and_eq_true]
    exact ⟨gate_of_denotes_ordinaryLift hD L, (htest _ (.ordinary Q) hD ⟨L⟩).mpr hQ⟩

end SymPlGH.Paper.FiniteType
