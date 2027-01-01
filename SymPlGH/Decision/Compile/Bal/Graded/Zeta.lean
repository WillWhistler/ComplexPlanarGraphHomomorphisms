module

public import SymPlGH.Decision.Branch.PrimMatchProg
public import SymPlGH.Decision.Compile.Bal.PosSearch

/-!
# A sentence with the root of unity pinned

Theorems 44.2 and 45.2: every literal entry of the palette of the odd cyclic
branch is `0` or a power of `ζ = exp(2πi/2^t)`, written as a fraction in the fraction `zetaN t` of the
chain of square roots `w₂, …, w_t` of `PrimZetaF`. The sentence of a certificate of the branch is
`zetaWrap t φ`: the chain of square roots is quantified first, its conditions `zetaAtoms t` are stated,
and `φ` (the sentence of the shape with its tests) is read in the environment that starts with the
chain.

So the described numbers are read past the chain: a sentence `φ` is read at the described numbers
`Lz ++ L` (`holds_zetaWrap`), at which `zetaN t` is `ζ` (`zetaWrap_sound`). Every literal of the palette
is read at that point by the compiler (whose literals are shifted past the matrix unknowns
only), and a literal carrying a number of the code is written shifted by `zetaVars t`
(`NumC.val_shift`). No variable shift on formulas is needed.

* `zetaWrap`, `holds_zetaWrap`, `zetaWrap_sound`, `zetaWrap_complete`;
* `zetaWrap_code`, `zetaWrap_code_computable`: the code of the sentence is computed from `t` and the code
  of `φ`.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.Decision.Compile.Bal.Graded

open SymPlGH.Decision.Run SymPlGH.Decision.RealTest SymPlGH.Decision.Branch

/-- **The sentence `φ` with the chain of square roots pinning `ζ = exp(2πi/2^t)` quantified first.** -/
def zetaWrap (t : ℕ) (φ : RFormula) : RFormula :=
  exN (zetaVars t) (.and (conjF (zetaAtoms t)) φ)

/-- Prepending a list of values to the assignment of a list is the assignment of the concatenation. -/
theorem prepend_envOf (L₁ L₂ : List ℝ) : prepend L₁ (envOf L₂) = envOf (L₁ ++ L₂) := by
  funext i
  simp only [prepend, envOf]
  by_cases h : i < L₁.length
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_left h]
  · simp [h, List.getD_eq_getElem?_getD, List.getElem?_append_right (Nat.le_of_not_lt h)]

/-- **The wrapped sentence holds at the described numbers `L`** exactly when for some chain `Lz` of
square roots satisfying `zetaAtoms t` the sentence `φ` holds at `Lz ++ L`. -/
theorem holds_zetaWrap (t : ℕ) (φ : RFormula) (L : List ℝ) :
    (zetaWrap t φ).Holds (envOf L) ↔
      ∃ Lz : List ℝ, Lz.length = zetaVars t ∧ (∀ a ∈ zetaAtoms t, Atom.Holds (envOf (Lz ++ L)) a) ∧
        φ.Holds (envOf (Lz ++ L)) := by
  rw [zetaWrap, holds_exN]
  simp only [RFormula.Holds, holds_conjF, prepend_envOf]

/-- **At a success of the wrapped sentence `zetaN t` is `ζ`** at the point where `φ` holds. -/
theorem zetaWrap_sound {t : ℕ} {φ : RFormula} {L : List ℝ} (h : (zetaWrap t φ).Holds (envOf L)) :
    ∃ Lz : List ℝ, Lz.length = zetaVars t ∧
      NumC.val (envOf (Lz ++ L)) (zetaN t) = zetaTwo t ∧ φ.Holds (envOf (Lz ++ L)) := by
  obtain ⟨Lz, hl, ha, hφ⟩ := (holds_zetaWrap t φ L).1 h
  refine ⟨Lz, hl, ?_, hφ⟩
  have := zeta_chain_sound Lz hl (envOf L) (by rw [prepend_envOf]; exact ha)
  rwa [prepend_envOf] at this

/-- **Completeness of the wrapper**: the chain of the true square roots satisfies the conditions, so a
sentence true at `Lz ++ L` for that chain gives a success. -/
theorem zetaWrap_complete (t : ℕ) (φ : RFormula) (L : List ℝ)
    (h : ∀ Lz : List ℝ, Lz.length = zetaVars t → NumC.val (envOf (Lz ++ L)) (zetaN t) = zetaTwo t →
      φ.Holds (envOf (Lz ++ L))) :
    (zetaWrap t φ).Holds (envOf L) := by
  obtain ⟨Lz, hl, ha⟩ := zeta_chain_complete t (envOf L)
  rw [prepend_envOf] at ha
  refine (holds_zetaWrap t φ L).2 ⟨Lz, hl, ha, h Lz hl ?_⟩
  have := zeta_chain_sound Lz hl (envOf L) (by rw [prepend_envOf]; exact ha)
  rwa [prepend_envOf] at this

/-- The code of the wrapped sentence. -/
theorem zetaWrap_code (t : ℕ) (φ : RFormula) :
    (zetaWrap t φ).code = exTokens (zetaVars t) (conjCode (zetaAtoms t) ++ φ.code ++ [(3, noAtom)]) := by
  rw [zetaWrap, code_exN]
  simp [RFormula.code, code_conjF]

/-- **The code of the wrapped sentence is computable** from `t` and the code of `φ`. -/
theorem zetaWrap_code_computable {α : Type} [Primcodable α] {t : α → ℕ} {φ : α → RFormula}
    (ht : Computable t) (hφ : Computable fun a => (φ a).code) :
    Computable fun a => (zetaWrap (t a) (φ a)).code := by
  have hz : Computable fun a => zetaVars (t a) :=
    (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.nat_sub.comp Primrec.id (Primrec.const 1))).to_comp.comp ht
  have hc : Computable fun a => conjCode (zetaAtoms (t a)) := by
    have h1 : Computable fun l : List Atom => conjCode l := by
      unfold conjCode
      exact (Primrec.list_cons.comp (Primrec.const _) (Primrec.list_flatMap Primrec.id
        (Primrec.list_cons.comp (Primrec.pair (Primrec.const 0) Primrec.snd)
          (Primrec.list_cons.comp (Primrec.const _) (Primrec.const []))).to₂)).to_comp
    exact h1.comp (zetaAtoms_computable.comp ht)
  have hb : Computable fun a => conjCode (zetaAtoms (t a)) ++ (φ a).code ++ [((3 : ℕ), noAtom)] :=
    (Primrec.list_append.to_comp.comp (Primrec.list_append.to_comp.comp hc hφ) (Computable.const _))
  exact (exTokens_computable.comp (Computable.pair hz hb)).of_eq fun a => (zetaWrap_code _ _).symm

end SymPlGH.Decision.Compile.Bal.Graded
