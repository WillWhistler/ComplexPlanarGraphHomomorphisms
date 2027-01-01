module

public import SymPlGH.Problem.Nonplanar.NonplanarSupport
public import SymPlGH.Problem.Nonplanar.NonplanarOpenCSPHardness

/-!
# A two-class binary readout of a complement-covariant table

If a nonzero Boolean table vanishes at the zero word and transforms by
one fixed sign under complement, any nonzero word splits its ports into
two nonempty classes. Identifying ports within each class yields a
binary table with zero diagonal and opposite entries related by that
sign. Its pointwise square is a literal scaled disequality, realized
using the nonplanar frame's reindexing and multiplication operations.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Problem
open SymPlGH.Statement
open SymPlGH.Complexity.Structured
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K]

/-- The nonzero support word supplies both classes of original ports.
The binary table uses this word literally as its port-to-variable
index, so repeated ports are handled by ordinary CSP reindexing. -/
theorem caiFuComplementCovariant_binaryPreparation
    {arity : ℕ} (f : (Fin arity → Fin 2) → K)
    (sign : K)
    (hzero : f (fun _ => 0) = 0)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = sign * f word)
    (point : Fin arity → Fin 2) (hpoint : f point ≠ 0) :
    (∃ port, point port = 0) ∧
    (∃ port, point port = 1) ∧
    (∀ u v : Fin 2,
      f (![u,v] ∘ point) =
        if u = v then 0 else if u = 0 then f point else sign * f point) := by
  have hone : f (fun _ => 1) = 0 := by
    have h := hcomplement (fun _ => 0)
    simpa [hzero] using h
  have hnotZero : point ≠ fun _ => 0 := by
    intro heq
    exact hpoint (heq ▸ hzero)
  have hnotOne : point ≠ fun _ => 1 := by
    intro heq
    exact hpoint (heq ▸ hone)
  have hhasOne : ∃ port, point port = 1 := by
    by_contra h
    push Not at h
    apply hnotZero
    funext port
    have hbit : point port = 0 ∨ point port = 1 := by omega
    exact hbit.resolve_right (h port)
  have hhasZero : ∃ port, point port = 0 := by
    by_contra h
    push Not at h
    apply hnotOne
    funext port
    have hbit : point port = 0 ∨ point port = 1 := by omega
    exact hbit.resolve_left (h port)
  have h00 : (![(0 : Fin 2),0] ∘ point) = (fun _ => 0) := by
    funext port
    have hbit : point port = 0 ∨ point port = 1 := by omega
    rcases hbit with h | h <;> simp [h]
  have h01 : (![0,1] ∘ point) = point := by
    funext port
    have hbit : point port = 0 ∨ point port = 1 := by omega
    rcases hbit with h | h <;> simp [h]
  have h10 : (![1,0] ∘ point) = (fun port => point port + 1) := by
    funext port
    have hbit : point port = 0 ∨ point port = 1 := by omega
    rcases hbit with h | h <;> simp [h]
  have h11 : (![(1 : Fin 2),1] ∘ point) = (fun _ => 1) := by
    funext port
    have hbit : point port = 0 ∨ point port = 1 := by omega
    rcases hbit with h | h <;> simp [h]
  refine ⟨hhasZero, hhasOne, ?_⟩
  intro u v
  fin_cases u <;> fin_cases v
  · change f (![0,0] ∘ point) = 0
    exact (congrArg f h00).trans hzero
  · change f (![0,1] ∘ point) = f point
    rw [h01]
  · change f (![1,0] ∘ point) = sign * f point
    rw [h10, hcomplement]
  · change f (![1,1] ∘ point) = 0
    exact (congrArg f h11).trans hone

/-- Squaring removes the complement sign and leaves exactly the
off-diagonal support with one nonzero scale. -/
theorem caiFuComplementCovariant_binarySquare
    {arity : ℕ} (f : (Fin arity → Fin 2) → K)
    (sign : K) (hsign : sign ^ 2 = 1)
    (hzero : f (fun _ => 0) = 0)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = sign * f word)
    (point : Fin arity → Fin 2) (hpoint : f point ≠ 0)
    (bits : Fin 2 → Fin 2) :
    f (bits ∘ point) ^ 2 =
      if bits 0 = bits 1 then 0 else (f point) ^ 2 := by
  have hbits : bits = ![bits 0,bits 1] := by
    funext port
    fin_cases port <;> rfl
  rw [hbits]
  have hread := (caiFuComplementCovariant_binaryPreparation
    f sign hzero hcomplement point hpoint).2.2
  rw [hread]
  by_cases heq : bits 0 = bits 1
  · simp [heq]
  · by_cases hfirst : bits 0 = 0
    · simp [hfirst]
    · simp [heq, hfirst, mul_pow, hsign]

/-- The pointwise square is a literal scaled disequality in the
nonplanar realization closure. It is obtained by a two-class port
identification followed by two copies of the resulting binary factor. -/
theorem caiFuComplementCovariant_scaledDisequality_realizable
    {arity : ℕ} (L : WeightedLanguage K 2)
    (f : (Fin arity → Fin 2) → K)
    (hreal : NonplanarRealizable L arity f)
    (sign : K) (hsign : sign ^ 2 = 1)
    (hzero : f (fun _ => 0) = 0)
    (hcomplement : ∀ word : Fin arity → Fin 2,
      f (fun port => word port + 1) = sign * f word)
    (point : Fin arity → Fin 2) (hpoint : f point ≠ 0) :
    NonplanarRealizable L 2
      (fun bits => if bits 0 = bits 1 then 0 else (f point) ^ 2) := by
  have hbinary : NonplanarRealizable L 2
      (fun bits => f (bits ∘ point)) := hreal.reindex point
  have hsquare := hbinary.pointwisePow L 2
  convert hsquare using 1
  funext bits
  exact (caiFuComplementCovariant_binarySquare f sign hsign hzero
    hcomplement point hpoint bits).symm

end SymPlGH.Bridge
