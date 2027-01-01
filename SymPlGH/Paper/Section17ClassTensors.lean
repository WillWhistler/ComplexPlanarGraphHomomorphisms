module

public import SymPlGH.Evaluation.Ordinary.ClassFieldState

/-!
# Lemma 17.2: the class tensors `g_{r,r'}`

The last clause of Lemma 17.2: for odd residues `r, r'` below the period, independently of each other, the function
of two indices
`g_{r,r'}(a, a') = conj h(a, a') · W_a(r) · Σ_{a''} h(a', a'') conj W_{a''}(r')`
is a class tensor (`classTensor_g`). Here `h` is the core of the lift and `W_a(r)` the moment of degree class `r`.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.Section17

open SymPlGH.Evaluation.Ordinary SymPlGH.Evaluation.Parity

variable {q : ℕ} {K : Type} [Field K] {ι : K →+* ℂ} {M : Matrix (Fin q) (Fin q) K}

/-- **Lemma 17.2, the tensors `g_{r,r'}`**: for odd `r, r'` below the period,
`g_{r,r'}(a, a') = conj h(a, a') W_a(r) Σ_{a''} h(a', a'') conj W_{a''}(r')` lies in the class library at two legs. -/
theorem classTensor_g (L : SymPlGH.Assembly.OrdinaryLift fun x y => ι (M x y)) (hdiag : ∀ a, L.core a a = 1)
    {r r' : ℕ} (hr : Odd r) (hr' : Odd r') (_hrh : r < L.period) (hrh' : r' < L.period) :
    (fun y : Fin 2 → Fin L.order => star (L.core (y 0) (y 1)) * liftMoment L (y 0) r *
      ∑ a'', L.core (y 1) a'' * star (liftMoment L a'' r')) ∈ (classLibrary L).values 2 :=
  oddLineState_mem L hdiag hr' hr hrh'

end SymPlGH.Paper.Section17
