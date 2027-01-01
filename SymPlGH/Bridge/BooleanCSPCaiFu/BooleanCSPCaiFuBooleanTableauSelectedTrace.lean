module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuBooleanTableauCoordinate

/-!
# A selected non-Boolean trace from the full support witness

The coordinate chosen by the vacuum-one Boolean support witness is
retained as a physical `Fin (n + 1)` port. If the zero section and
the all-one trace have affine support, the latter takes the literal
values two and one. This is the algebraic induction step of Cai–Fu
Lemma 3.10 before the physical trace query is installed.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.GHStatement

/-- The vacuum word remains the vacuum suffix after fixing any port
to zero. -/
theorem caiFuBooleanSectionAt_zeroVacuum
    {K : Type} {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (port : Fin (n + 1)) :
    caiFuBooleanSectionAt table port 0 (fun _ => 0) =
      table (fun _ => 0) := by
  change table (port.insertNth 0 (fun _ => 0)) =
    table (fun _ => 0)
  congr 1
  apply Fin.insertNth_eq_iff.mpr
  constructor <;> rfl

/-- Exact non-Boolean all-one trace at some ordered physical port.
The affine hypotheses are stated for every port because the support
witness determines the useful coordinate only after it is chosen. -/
theorem caiFuBoolean_vacuumOne_selectedTrace_notScaled
    {K : Type} [Field K] [CharZero K] {n : ℕ}
    (table : (Fin (n + 1) → Fin 2) → K)
    (hboolean : ∀ word, table word = 0 ∨ table word = 1)
    (hzero : table (fun _ => 0) = 1)
    (first second : Fin (n + 1) → Fin 2)
    (hfirst : table first = 1)
    (hsecond : table second = 1)
    (hmissing : table (binaryXor first second) = 0)
    (hzeroAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, caiFuBooleanSectionAt table port 0⟩)
    (htraceAffine : ∀ port : Fin (n + 1),
      IsBinaryAffineSupport
        ⟨n, fun bits =>
          caiFuBooleanSectionAt table port 0 bits +
            caiFuBooleanSectionAt table port 1 bits⟩) :
    ∃ port : Fin (n + 1),
      ¬ CaiFuScaledBooleanTable
        (fun bits =>
          caiFuBooleanSectionAt table port 0 bits +
            caiFuBooleanSectionAt table port 1 bits) := by
  obtain ⟨port, a, b, ha, hb, hmiss⟩ :=
    caiFuBoolean_vacuumOne_orientedXorSection
      table hzero first second hfirst hsecond hmissing
  have hboolZero : ∀ bits,
      caiFuBooleanSectionAt table port 0 bits = 0 ∨
        caiFuBooleanSectionAt table port 0 bits = 1 := by
    intro bits
    exact hboolean _
  have hboolOne : ∀ bits,
      caiFuBooleanSectionAt table port 1 bits = 0 ∨
        caiFuBooleanSectionAt table port 1 bits = 1 := by
    intro bits
    exact hboolean _
  refine ⟨port, ?_⟩
  exact caiFuBooleanTableau_vacuumOne_of_affineSupports
    (caiFuBooleanSectionAt table port 0)
    (caiFuBooleanSectionAt table port 1)
    hboolZero hboolOne
    ((caiFuBooleanSectionAt_zeroVacuum table port).trans hzero)
    a b ha hb hmiss (hzeroAffine port) (htraceAffine port)

end SymPlGH.Bridge
