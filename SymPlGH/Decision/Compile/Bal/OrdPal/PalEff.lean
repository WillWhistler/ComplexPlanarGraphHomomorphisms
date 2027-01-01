module

public import SymPlGH.Decision.Compile.Bal.OrdPal.Gen

@[expose] public section

attribute [local simp] Function.swap

/-!
# The adjoints of the primitive states of the palette as closed primitive states

See Theorem 43.4. The adjoint of the primitive state of a generator (or of its adjoint) is the
nested cap of its word applied after the primitive state of the adjoint generator (`sigmaA_flip`, in
coordinates): `σ_p^† = cap ∘ (σ_{p*} ⊗ 1)`, since the cups of the two sorts have unimodular
coefficients.
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open SymPlGH.Decision.Diagram

variable {Col : Type} [DecidableEq Col] [Fintype Col] [ColNum Col] [Nonempty Col]

/-- The colour weight of reversed sort and colour lists of equal length is unchanged. -/
theorem cwL_reverse (P : PalData Col) :
    ∀ (ss : List Bool) (cs : List Col), ss.length = cs.length →
      cwL P ss.reverse cs.reverse = cwL P ss cs
  | [], [], _ => rfl
  | [], _ :: _, h => by simp at h
  | _ :: _, [], h => by simp at h
  | s :: ss, c :: cs, h => by
    simp only [List.reverse_cons]
    rw [cwL_append P (by simp; simpa using h), cwL_reverse P ss cs (by simpa using h)]
    simp only [cwL]
    ring

/-- Swapping the adjoint flag of a generator tensor conjugates it with the arguments exchanged. -/
theorem tensA_not (P : PalData Col) (g : Gen) (adj : Bool) (a b : List Col) :
    g.tensA P (!adj) a b = star (g.tensA P adj b a) := by
  cases adj <;> simp [Gen.tensA]

/-- **The adjoint of a primitive state** in coordinates: the primitive state of the adjoint generator at
the reversed colours, times the conjugate cup coefficients. -/
theorem sigmaA_flip (P : PalData Col) (hH : ∀ c, star (P.H c c) * P.H c c = 1) (g : Gen) (adj : Bool)
    (x : List Col) (hx : x.length = (g.srcA adj).length + (g.tgtA adj).length) :
    sigmaA P g (!adj) x.reverse [] * star (cwL P ((g.srcA adj).reverse ++ g.tgtA adj) x) =
      star (sigmaA P g adj x []) := by
  set S := g.srcA adj
  set T := g.tgtA adj
  obtain ⟨xs, xt, rfl, hs, ht⟩ : ∃ xs xt, x = xs ++ xt ∧ xs.length = S.length ∧ xt.length = T.length :=
    ⟨x.take S.length, x.drop S.length, (List.take_append_drop _ _).symm, by simp; omega, by simp; omega⟩
  have hS' : g.srcA (!adj) = T := by cases adj <;> rfl
  simp only [sigmaA, hS', List.reverse_append]
  have e1 : (xt.reverse ++ xs.reverse).take T.length = xt.reverse := by simp [ht]
  have e2 : (xt.reverse ++ xs.reverse).drop T.length = xs.reverse := by simp [ht]
  have e3 : (xs ++ xt).take S.length = xs := by simp [hs]
  have e4 : (xs ++ xt).drop S.length = xt := by simp [hs]
  have hc : cwL P S.reverse xs = cwL P S xs.reverse := by
    rw [← cwL_reverse P S xs.reverse (by simp [hs]), List.reverse_reverse]
  rw [e1, e2, e3, e4, List.reverse_reverse, tensA_not, cwL_append P (by simp [hs]) T xt, hc]
  have hu := cwL_unit P hH T xt
  rw [star_mul', star_mul']
  calc star (g.tensA P adj xt xs.reverse) * cwL P T xt * (star (cwL P S xs.reverse) * star (cwL P T xt))
      = star (g.tensA P adj xt xs.reverse) * star (cwL P S xs.reverse) * (star (cwL P T xt) * cwL P T xt) := by
        ring
    _ = _ := by rw [hu, mul_one]

end SymPlGH.Decision.Compile.Bal.OrdPal
