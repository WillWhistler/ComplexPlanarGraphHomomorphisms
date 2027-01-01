module

public import SymPlGH.Problem.Marked.MarkedNeutralCycleSeams
public import SymPlGH.Problem.Marked.MarkedUniformOperators

/-!
# A planar partial trace on a neutral exterior word

The last input and output ports are adjacent across the cyclic
cut. Closing these neutral sites preserves every interior port
in its original order. Iteration traces a whole trailing word.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted.MarkedRectangularOperator

open SymPlGH.TwoSorted.ResidueBoundaryGadget
open scoped Classical

variable {l r a b : ℕ} {P : Presentation l r} {R : ResiduePalette P}

private theorem snoc_comp_cast {S : Type} {n m : ℕ} (h : n = m) (u : Fin m → S) (x : S) :
    Fin.snoc (u ∘ Fin.cast h) x = Fin.snoc u x ∘ Fin.cast (congrArg (·+1) h) := by
  subst m
  rfl

private theorem operatorContour_snoc {S : Type} (u : Fin a → S) (v : Fin b → S) (x y : S) :
    operatorContour (Fin.snoc u x) (Fin.snoc v y) =
      (Fin.cons x (Fin.snoc (operatorContour u v) y)) ∘
        Fin.cast (by omega : (a+1)+(b+1) = (a+b)+2) := by
  simp only [operatorContour,Fin.snoc_comp_rev,Fin.append_cons,Fin.append_snoc,
    snoc_comp_cast,Fin.cons_snoc_eq_snoc_cons]

/-- The outer planar trace of one site, with exactly the
original untraced rectangular cut. -/
theorem exists_neutralTraceLastPort {u : Fin a → Bool} {v : Fin b → Bool} (side : Bool)
    (G : MarkedRectangularOperator R (Fin.snoc u side) (Fin.snoc v side) (fun _ => 0) (fun _ => 0)) :
    ∃ H : MarkedRectangularOperator R u v (fun _ => 0) (fun _ => 0),
      ∀ y x, H.table y x = ∑ state : Fin l ⊕ Fin r, G.table (Fin.snoc y state) (Fin.snoc x state) := by
  let width : (a+b)+2 = (a+1)+(b+1) := by omega
  let T := G.gadget.castMarkedBoundary width
  have word : operatorContour (Fin.snoc u side) (Fin.snoc v side) ∘ Fin.cast width =
      Fin.cons side (Fin.snoc (operatorContour u v) side) := by
    rw [operatorContour_snoc]
    funext i
    simp only [Function.comp_apply,Fin.cast_cast,Fin.cast_eq_self]
  let S := (word ▸ T : ResidueBoundaryGadget R _)
  have valid : S.HasNeutralPorts := by
    intro i
    rw [show S = word ▸ T from rfl,castMarkedWord_current,castMarkedBoundary_current,← congrFun word i]
    exact G.hasNeutralPorts_of_zeroCurrents (Fin.cast width i)
  obtain ⟨U,neutral,read⟩ := S.exists_neutralMarkedWrapTrace side valid
  refine ⟨{ gadget := U
            entry := ?_
            exit := ?_ },?_⟩
  · intro i
    simpa only [add_zero,operatorContour,Fin.append_left,Function.comp_apply,Fin.rev_rev]
      using neutral (Fin.castAdd b i.rev)
  · intro i
    simpa only [sub_zero,operatorContour,Fin.append_right] using neutral (Fin.natAdd a i)
  · intro y x
    change U.tensor (operatorContour x y) = _
    rw [read]
    apply Finset.sum_congr rfl
    intro state _
    dsimp only [S,T]
    rw [castMarkedWord_tensor,castMarkedBoundary_tensor]
    exact congrArg G.gadget.tensor (operatorContour_snoc x y state state).symm

private theorem append_snoc_init {S : Type*} {n : ℕ} (u : Fin a → S) (w : Fin (n+1) → S) :
    Fin.append u w = Fin.snoc (Fin.append u (Fin.init w)) (w (Fin.last n)) := by
  rw [← Fin.append_snoc,Fin.snoc_init_self]

private def snocAssignment (S : Type*) (n : ℕ) : ((Fin n → S) × S) ≃ (Fin (n+1) → S) where
  toFun z := Fin.snoc z.1 z.2
  invFun z := (Fin.init z,z (Fin.last n))
  left_inv _ := by simp
  right_inv := Fin.snoc_init_self

private theorem table_wordTransport {n m : ℕ}
    {u u' : Fin n → Bool} {v v' : Fin m → Bool}
    (G : MarkedRectangularOperator R u v (fun _ => 0) (fun _ => 0))
    (left : u = u') (right : v = v') :
    (right ▸ left ▸ G : MarkedRectangularOperator R u' v' (fun _ => 0) (fun _ => 0)).table = G.table := by
  subst u' v'
  rfl

private theorem append_noPorts {S : Type*} (u : Fin a → S) (v : Fin 0 → S) : Fin.append u v = u := by
  rw [Fin.append_right_nil _ _ rfl]
  rfl

/-- The full exterior trace is a sum over trailing assignments.
Every shared port of the retained word is kept as its original
external occurrence. -/
theorem exists_neutralTraceLastWord {u : Fin a → Bool} {v : Fin b → Bool} {n : ℕ}
    (probe : Fin n → Bool)
    (G : MarkedRectangularOperator R (Fin.append u probe) (Fin.append v probe) (fun _ => 0) (fun _ => 0)) :
    ∃ H : MarkedRectangularOperator R u v (fun _ => 0) (fun _ => 0),
      ∀ y x, H.table y x = ∑ z : Fin n → Fin l ⊕ Fin r, G.table (Fin.append y z) (Fin.append x z) := by
  induction n with
  | zero =>
    have changeLeft : Fin.append u probe = u := append_noPorts _ _
    have changeRight : Fin.append v probe = v := append_noPorts _ _
    refine ⟨changeRight ▸ changeLeft ▸ G,?_⟩
    intro y x
    have onlyU (z : Fin 0 → Fin l ⊕ Fin r) : Fin.append x z = x := append_noPorts _ _
    have onlyV (z : Fin 0 → Fin l ⊕ Fin r) : Fin.append y z = y := append_noPorts _ _
    simp only [onlyU,onlyV,Finset.sum_const,Finset.card_univ,Fintype.card_fun,Fintype.card_fin,pow_zero,one_nsmul]
    rw [table_wordTransport]
  | succ n ih =>
    let S : MarkedRectangularOperator R
        (Fin.snoc (Fin.append u (Fin.init probe)) (probe (Fin.last n)))
        (Fin.snoc (Fin.append v (Fin.init probe)) (probe (Fin.last n))) (fun _ => 0) (fun _ => 0) :=
      append_snoc_init v probe ▸ append_snoc_init u probe ▸ G
    have same : S.table = G.table := table_wordTransport G (append_snoc_init u probe) (append_snoc_init v probe)
    obtain ⟨T,one⟩ := S.exists_neutralTraceLastPort (probe (Fin.last n))
    obtain ⟨H,all⟩ := ih (Fin.init probe) T
    refine ⟨H,fun y x => ?_⟩
    rw [all]
    simp_rw [one,same]
    rw [← Equiv.sum_comp (snocAssignment (Fin l ⊕ Fin r) n),Fintype.sum_prod_type]
    apply Finset.sum_congr rfl
    intro z _
    apply Finset.sum_congr rfl
    intro state _
    change G.table (Fin.snoc (Fin.append y z) state) (Fin.snoc (Fin.append x z) state) =
      G.table (Fin.append y (Fin.snoc z state)) (Fin.append x (Fin.snoc z state))
    rw [Fin.append_snoc,Fin.append_snoc]

end SymPlGH.TwoSorted.MarkedRectangularOperator
