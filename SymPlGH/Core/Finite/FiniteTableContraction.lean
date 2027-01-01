module

public import SymPlGH.Core.Finite.FiniteRowMinors

/-!
# Separating finite tables by column contractions

If two independent tables become dependent after every common
column contraction, the tables have one common left factor.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open scoped BigOperators Classical

variable {K I J : Type*} [Field K]

/-- Independence of two functions is witnessed by a nonzero two-by-two minor. -/
theorem function_pair_independent_iff_nonzero_minor (u v : I → K) :
    LinearIndependent K ![u,v] ↔ ∃ i j, u i * v j ≠ u j * v i := by
  constructor
  · intro independent
    by_contra! minors
    have left : u ≠ 0 := by simpa using independent.ne_zero (0 : Fin 2)
    have right : v ≠ 0 := by simpa using independent.ne_zero (1 : Fin 2)
    obtain ⟨scalar,_,values⟩ := (nonzeroRowProportional_iff_all_minors_zero u v left right).mpr minors
    exact (LinearIndependent.pair_iff' left).mp independent scalar (funext fun i => (values i).symm)
  · rintro ⟨i,j,live⟩
    refine LinearIndependent.pair_iff.mpr (fun a b eq => ⟨?_,?_⟩)
    all_goals
      have atI : a * u i + b * v i = 0 := congrFun eq i
      have atJ : a * u j + b * v j = 0 := congrFun eq j
    · have cancel : a * (u i * v j - u j * v i) = 0 := by
        linear_combination v j * atI - v i * atJ
      exact (mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr live)
    · have cancel : b * (u i * v j - u j * v i) = 0 := by
        linear_combination u i * atJ - u j * atI
      exact (mul_eq_zero.mp cancel).resolve_right (sub_ne_zero.mpr live)

variable [Fintype J]

/-- Pair a table with a column weight, leaving its row index open. -/
def contractColumns (U : I → J → K) (w : J → K) : I → K :=
  fun i => ∑ j, w j * U i j

def columnUnit (j : J) : J → K := fun k => if k = j then 1 else 0

@[simp] theorem contractColumns_unit (U : I → J → K) (j : J) (i : I) :
    contractColumns U (columnUnit j) i = U i j := by
  simp [contractColumns,columnUnit]

/-- Column contraction is additive. -/
theorem contractColumns_add (U : I → J → K) (w w' : J → K) (i : I) :
    contractColumns U (w+w') i = contractColumns U w i + contractColumns U w' i := by
  simp only [contractColumns,Pi.add_apply,add_mul,Finset.sum_add_distrib]

private theorem contractColumns_sub_mul (U V : I → J → K) (w : J → K) (c : K) (i : I) :
    contractColumns (fun i j => V i j - c * U i j) w i =
      contractColumns V w i - c * contractColumns U w i := by
  simp only [contractColumns,mul_sub,Finset.sum_sub_distrib,Finset.mul_sum]
  congr 1
  exact Finset.sum_congr rfl (fun _ _ => mul_left_comm ..)

/-- If every common column contraction of two independent tables
has zero minors, the original tables have a common row-index factor.
The column-index factors are still independent. -/
theorem common_column_factor_of_dependent_contractions
    (U V : I → J → K)
    (independent : LinearIndependent K ![(fun p : I × J => U p.1 p.2),
      (fun p : I × J => V p.1 p.2)])
    (dependent : ∀ w : J → K, ¬ LinearIndependent K ![contractColumns U w,contractColumns V w]) :
    ∃ (a : I → K) (u v : J → K), a ≠ 0 ∧ LinearIndependent K ![u,v] ∧
      (∀ i j, U i j = a i * u j) ∧ (∀ i j, V i j = a i * v j) := by
  let flatU (p : I × J) := U p.1 p.2
  let flatV (p : I × J) := V p.1 p.2
  have left : flatU ≠ 0 := by simpa [flatU] using independent.ne_zero (0 : Fin 2)
  have someEntry : ∃ p, flatU p ≠ 0 := by contrapose! left; exact funext left
  obtain ⟨⟨row,col⟩, pivot⟩ := someEntry
  change U row col ≠ 0 at pivot
  let c := V row col / U row col
  let D (i : I) (j : J) := V i j - c * U i j
  have Dpivot : D row col = 0 := by dsimp [D,c]; rw [div_mul_cancel₀ _ pivot,sub_self]
  have minors (w : J → K) (i : I) :
      contractColumns U w row * contractColumns D w i =
        contractColumns U w i * contractColumns D w row := by
    have vanishes := dependent w
    rw [function_pair_independent_iff_nonzero_minor] at vanishes
    push Not at vanishes
    have original := vanishes row i
    simp only [D,contractColumns_sub_mul]
    linear_combination original
  have Dcol (i : I) : D i col = 0 := by
    have e := minors (columnUnit col) i
    simp only [contractColumns_unit,Dpivot,mul_zero] at e
    exact (mul_eq_zero.mp e).resolve_left pivot
  let a (i : I) := U i col / U row col
  have aPivot : a row = 1 := div_self pivot
  have Dfact (i : I) (j : J) : D i j = a i * D row j := by
    have sum := minors (columnUnit col + columnUnit j) i
    have single := minors (columnUnit j) i
    simp only [contractColumns_add,contractColumns_unit,Dcol,zero_add] at sum
    simp only [contractColumns_unit] at single
    change D i j = (U i col / U row col) * D row j
    rw [div_mul_eq_mul_div,eq_div_iff pivot]
    linear_combination sum - single
  have someCol : ∃ j, D row j ≠ 0 := by
    by_contra! allZero
    apply (LinearIndependent.pair_iff' left).mp independent c
    funext p
    have e : D p.1 p.2 = 0 := by rw [Dfact,allZero,mul_zero]
    exact (sub_eq_zero.mp e).symm
  obtain ⟨probe, hprobe⟩ := someCol
  have UfactLive (i : I) (j : J) (live : D row j ≠ 0) : U i j = a i * U row j := by
    have e := minors (columnUnit j) i
    simp only [contractColumns_unit,Dfact i j] at e
    apply mul_right_cancel₀ live
    linear_combination -e
  have Ufact (i : I) (j : J) : U i j = a i * U row j := by
    by_cases live : D row j = 0
    · have e := minors (columnUnit probe + columnUnit j) i
      simp only [contractColumns_add,contractColumns_unit,Dfact i j,Dfact i probe,
        live,mul_zero,add_zero,UfactLive i probe hprobe] at e
      apply mul_right_cancel₀ hprobe
      linear_combination -e
    · exact UfactLive i j live
  have Vfact (i : I) (j : J) : V i j = a i * V row j := by
    have e := Dfact i j
    simp only [D,Ufact i j] at e
    linear_combination e
  have nonzero : a ≠ 0 := by
    intro zero
    have e := congrFun zero row
    rw [aPivot] at e
    exact one_ne_zero e
  refine ⟨a,U row,V row,nonzero,?_,Ufact,Vfact⟩
  obtain ⟨p,q,witness⟩ := (function_pair_independent_iff_nonzero_minor flatU flatV).mp independent
  refine (function_pair_independent_iff_nonzero_minor _ _).mpr ⟨p.2,q.2,?_⟩
  intro equal
  apply witness
  dsimp only [flatU,flatV]
  rw [Ufact p.1 p.2,Ufact q.1 q.2,Vfact p.1 p.2,Vfact q.1 q.2,
    mul_mul_mul_comm, mul_mul_mul_comm (a q.1)]
  rw [mul_comm (a q.1),equal]

end SymPlGH
