module

public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryNamedResources
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76OneUnaryPlanarQuery
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuCor710NamedTargetCoverage
public import SymPlGH.Bridge.BooleanCSP.BooleanCSPPlanarLabelEmbeddingProgram
public import SymPlGH.Bridge.BooleanCSPCaiFuCor76.BooleanCSPCaiFuCor76PlanarFiniteQuery
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualUnaryPowers
/-!
# Cai–Fu fourth-root query in the mixed right language

The two-symbol output of the checked fourth-root compiler is relabelled
into the original fixed right language with one ordered ternary table
adjoined. The ternary receives the new label; the projective unary
uses its original named right label. This is a costed planar CSP
source conversion, with no derived unary treated as an original label.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement
open SymPlGH.Problem
open SymPlGH.Problem.CSP
open SymPlGH.Reduction.Exact

/-- The original right language together with one ordered ternary
symbol `g`. -/
abbrev caiFuCor76MixedLanguage
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) : WeightedLanguage P.K 2 :=
  caiFuCor710NamedAmbientLanguage P table

private theorem signatureTable_cast_eq_mixed
    {K : Type} {d arity : ℕ}
    {first second : Statement.Signature K d}
    (heq : first = second)
    (hfirst : first.arity = arity)
    (hsecond : second.arity = arity)
    (bits : Fin arity → Fin d) :
    first.table (bits ∘ Fin.cast hfirst) =
      second.table (bits ∘ Fin.cast hsecond) := by
  cases heq
  rfl

/-- The adjoined ternary and an original named projective unary give
the exact two target tables of the fourth-root power printer. -/
theorem caiFuCor76_mixedNamedResources
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    CaiFuCor76OneUnaryNamedResources
      (caiFuCor76MixedLanguage P table)
      table right.scalar ω := by
  constructor
  · let label : Fin
        (caiFuCor76MixedLanguage P table).signatureCount :=
      ⟨P.palette.right.length, by
        simp [caiFuCor76MixedLanguage,
          caiFuCor710NamedAmbientLanguage, languageOfList]⟩
    have hget :
        (P.palette.right ++ [caiFuActualTernarySignature table]).get
          label = caiFuActualTernarySignature table := by
      change (P.palette.right ++ [caiFuActualTernarySignature table])[P.palette.right.length] = _
      simp [List.getElem_append_right]
    have harity :
        (caiFuCor76MixedLanguage P table).arity label = 3 := by
      change
        ((P.palette.right ++
          [caiFuActualTernarySignature table]).get label).arity = 3
      rw [hget]
      rfl
    refine ⟨label, harity, ?_⟩
    intro bits
    change
      ((P.palette.right ++
        [caiFuActualTernarySignature table]).get label).table
          (bits ∘ Fin.cast harity) = table bits
    calc
      _ = (caiFuActualTernarySignature table).table
          (bits ∘ Fin.cast (show
            (caiFuActualTernarySignature table).arity = 3 from rfl)) :=
        signatureTable_cast_eq_mixed hget harity rfl bits
      _ = table bits := by
        change table (bits ∘ Fin.cast _) = table bits
        congr 1
  · let label : Fin
        (caiFuCor76MixedLanguage P table).signatureCount :=
      ⟨right.label.val, by
        simp [caiFuCor76MixedLanguage,
          caiFuCor710NamedAmbientLanguage, languageOfList]⟩
    have hget :
        (P.palette.right ++ [caiFuActualTernarySignature table]).get
          label = P.palette.right.get right.label := by
      change (P.palette.right ++
        [caiFuActualTernarySignature table])[right.label.val] =
          P.palette.right[right.label.val]
      exact List.getElem_append_left right.label.isLt
    have harity :
        (caiFuCor76MixedLanguage P table).arity label = 1 := by
      change
        ((P.palette.right ++
          [caiFuActualTernarySignature table]).get label).arity = 1
      rw [hget]
      exact right.arityEq
    refine ⟨label, harity, ?_⟩
    intro bits
    change
      ((P.palette.right ++
        [caiFuActualTernarySignature table]).get label).table
          (bits ∘ Fin.cast harity) =
        right.scalar * (if bits 0 = 0 then 1 else ω)
    calc
      _ = (P.palette.right.get right.label).table
          (bits ∘ Fin.cast right.arityEq) :=
        signatureTable_cast_eq_mixed hget harity right.arityEq bits
      _ = right.scalar * (if bits 0 = 0 then 1 else ω) := by
        have hbits : bits = ![bits 0] := by
          funext port
          fin_cases port
          rfl
        calc
          (P.palette.right.get right.label).table
              (bits ∘ Fin.cast right.arityEq) =
            (P.palette.right.get right.label).table
              (![bits 0] ∘ Fin.cast right.arityEq) := by
                exact congrArg
                  (fun row : Fin 1 → Fin 2 =>
                    (P.palette.right.get right.label).table
                      (row ∘ Fin.cast right.arityEq)) hbits
          _ = _ := right.table (bits 0)

/-- Fixed label map from the two-symbol fourth-root target to
`F ∪ {g}`. Its unary label is an original palette index, and its
ternary label is the single adjoined symbol. -/
noncomputable def caiFuCor76MixedEmbedding
    (P : Presentation 2)
    (table : (Fin 3 → Fin 2) → P.K) (ω : P.K)
    (right : CaiFuNamedRightProjectiveUnary P ω) :
    CSPFixedLabelEmbedding
      (caiFuCor76NamedPowerTargetLanguage table right.scalar ω)
      (caiFuCor76MixedLanguage P table) := by
  let coverage := caiFuCor76OneUnaryNamedResources_cover_target
    (caiFuCor76MixedLanguage P table) table right.scalar ω
    (caiFuCor76_mixedNamedResources P table ω right)
  exact {
    label index := Classical.choose (coverage index)
    arity_eq index :=
      Classical.choose (Classical.choose_spec (coverage index))
    table_eq index bits :=
      (Classical.choose_spec (Classical.choose_spec
        (coverage index))) bits }

end SymPlGH.Bridge
