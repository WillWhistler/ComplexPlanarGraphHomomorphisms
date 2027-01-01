module

public import SymPlGH.Paper.RealHadamard.PaleyCube
public import SymPlGH.Hardness.Sorted.SortedNecessityClosed

@[expose] public section

attribute [local simp] Function.swap

/-!
# Hardness of the untwinned Paley edge

The Paley matrix `H` of order twelve, read as a sorted edge with no twin bits, is a periodic
lift of itself: singleton classes, trivial phases and scale, and the real Hadamard core `H`.
Sorted necessity (Theorem 29.1) says that a nonhard sorted sheet has finite raw type.
The cube table fails finite raw type, so the untwinned edge is hard, over every exact field
presentation of its entries.
-/

noncomputable section

namespace SymPlGH.Paper.RealHadamard

open SymPlGH.Assembly SymPlGH.FiniteType PlanarCounting.Statement SymPlGH.GHStatement

/-- The Paley edge over the field of an exact field presentation. -/
def paleyEdge (F : ExactFieldPresentation) : Fin 12 → Fin 12 → F.K := fun i j => (paley i j : F.K)

/-- The Paley matrix as a periodic lift of itself, with singleton classes. -/
def paleyLift (F : ExactFieldPresentation) :
    PeriodicLift fun x y => F.complexEmbedding (paleyEdge F x y) where
  order := 12
  order_pos := by norm_num
  rowClass := id
  colClass := id
  rowSize := 1
  colSize := 1
  rowSize_pos := one_pos
  colSize_pos := one_pos
  row_card a := by simp
  col_card b := by simp
  scale := 1
  scale_ne_zero := one_ne_zero
  rowPhase _ := 1
  colPhase _ := 1
  core := paley.map (Int.cast : ℤ → ℂ)
  rowPhase_torsion _ := ⟨1, one_pos, one_pow 1⟩
  colPhase_torsion _ := ⟨1, one_pos, one_pow 1⟩
  core_torsion a b := ⟨2, two_pos, by
    rcases paley_entry a b with h | h <;> simp [Matrix.map_apply, h]⟩
  hadamard := by
    have h := congrArg (fun M : Matrix (Fin 12) (Fin 12) ℤ => M.map (Int.castRingHom ℂ))
      paley_mul_transpose
    simp only [Matrix.map_mul, Matrix.transpose_map] at h
    have hc : (paley.map (Int.cast : ℤ → ℂ)).conjTranspose =
        paley.transpose.map (Int.castRingHom ℂ) := by
      ext i j
      simp [Matrix.conjTranspose_apply]
    rw [hc]
    refine h.trans ?_
    ext i j
    rw [Matrix.map_apply, Matrix.smul_apply, Matrix.smul_apply]
    by_cases hij : i = j
    · subst hij
      simp [Matrix.one_apply_eq]
    · simp [Matrix.one_apply_ne hij]
  entry x y := by simp [paleyEdge, Matrix.map_apply]

theorem paleyEdge_isSheet (F : ExactFieldPresentation) :
    (EdgeProblem.sorted F (paleyEdge F)).IsSheet :=
  ⟨paleyLift F⟩

/-- The untwinned Paley edge fails finite raw type over every exact field presentation. -/
theorem paleyEdge_not_frt (F : ExactFieldPresentation) :
    ¬ EdgeProblem.FRT (.sorted F (paleyEdge F)) := by
  have e : (Matrix.of (paleyEdge F)) = paleyRat.map (algebraMap ℚ F.K) := by
    ext i j
    simp [paleyEdge, paleyRat, Matrix.map_apply]
  change ¬ SortedFRT (Matrix.of (paleyEdge F))
  rw [e, sortedFRT_map_iff]
  exact paley_not_sortedFRT

/-- **Hardness of the untwinned Paley edge.** The Paley matrix of order twelve as a sorted
edge with no twin bits defines a hard planar counting problem, by sorted necessity and the
failure of finite raw type at the cube. -/
theorem paleyEdge_isTuringHard (F : ExactFieldPresentation) :
    IsTuringHard (EdgeProblem.sorted F (paleyEdge F)).member.2 := by
  by_contra h
  exact paleyEdge_not_frt F
    (SymPlGH.Hardness.Sorted.sortedNecessity F (paleyEdge F) (paleyEdge_isSheet F) h)

end SymPlGH.Paper.RealHadamard
