module

public import SymPlGH.Core.Code.CodeDiagramMatrices
public import SymPlGH.Core.Physical.PhysicalCopyPairTests
public import SymPlGH.Core.AdjacentTranspositionQuadraticWord
public import SymPlGH.Literature.CodeDiagramWordCopyAlgebra
public import Mathlib.LinearAlgebra.Matrix.Trace

/-!
# Equality tests on an original ordered code word

An adjacent two-port diagram is padded by the original
code identities. Transporting the COPY equality test to a
pair of distinct positions uses actual exchange diagrams.
-/

@[expose] public section

noncomputable section

namespace SymPlGH

open CopyPartition Equiv Matrix
open scoped Classical Matrix

variable {C : Type} [Fintype C] [DecidableEq C]

namespace CodeDiagram

/-- Rename both arities of an endomorphism without moving a port. -/
def castWord {a b : ℕ} (d : CodeDiagram a a) (h : a = b) : CodeDiagram b b := h ▸ d

end CodeDiagram

namespace CodeDiagramSeed

variable (S : CodeDiagramSeed C)

private theorem read_castWord {a b : ℕ} (d : CodeDiagram a a) (h : a = b) :
    S.read (d.castWord h) = (S.read d).submatrix (fun x => x ∘ Fin.cast h) (fun x => x ∘ Fin.cast h) := by
  subst b
  rfl

variable {n : ℕ}

private abbrev suffix (i : Fin n) := n-(i.val+1)

private theorem local_width (i : Fin n) : (i.val+2)+suffix i = n+1 := by
  have := i.isLt
  unfold suffix
  omega

private def localPair (d : CodeDiagram 2 2) (i : Fin n) : CodeDiagram (n+1) (n+1) :=
  (((CodeDiagram.identity i.val).tensor d).tensor (CodeDiagram.identity (suffix i))).castWord (local_width i)

private abbrev prefixPin (i : Fin n) (j : Fin i.val) : Fin (n+1) :=
  Fin.cast (local_width i) (Fin.castAdd (suffix i) (Fin.castAdd 2 j))

private abbrev suffixPin (i : Fin n) (j : Fin (suffix i)) : Fin (n+1) :=
  Fin.cast (local_width i) (Fin.natAdd (i.val+2) j)

private theorem local_pair_split {V : Type} (i : Fin n) (x : Fin (n+1) → V) :
    x ∘ Fin.cast (local_width i) =
      Fin.append (Fin.append (x ∘ prefixPin i) (x ∘ adjacentWirePorts i)) (x ∘ suffixPin i) := by
  funext j
  refine Fin.addCases (fun h => ?_) (fun h => ?_) j
  · rw [Fin.append_left]
    refine Fin.addCases (fun k => ?_) (fun k => ?_) h
    · rw [Fin.append_left]
      rfl
    · rw [Fin.append_right]
      exact congrArg x (Fin.ext rfl)
  · rw [Fin.append_right]
    rfl

private theorem equal_off_pair {V : Type} (i : Fin n) (y x : Fin (n+1) → V) :
    EqualOffPorts (adjacentWirePorts i) y x ↔
      y ∘ prefixPin i = x ∘ prefixPin i ∧ y ∘ suffixPin i = x ∘ suffixPin i := by
  have off (j : Fin (n+1)) : j ∉ Set.range (adjacentWirePorts i) ↔
      j.val < i.val ∨ i.val+2 ≤ j.val := by
    constructor
    · intro absent
      by_contra! both
      let here : Fin 2 := ⟨j.val-i.val,by omega⟩
      exact absent ⟨here,Fin.ext (by change i.val + (j.val-i.val) = j.val; omega)⟩
    · rintro (early | late) ⟨here,rfl⟩
      · change i.val + here.val < i.val at early
        omega
      · change i.val+2 ≤ i.val + here.val at late
        have := here.isLt
        omega
  constructor
  · intro agreeing
    exact ⟨funext fun j => agreeing _ ((off _).2 (.inl j.isLt)),
      funext fun j => agreeing _ ((off _).2 (.inr (Nat.le_add_right _ _)))⟩
  · rintro ⟨before,after⟩ j notPair
    rcases (off j).1 notPair with early | late
    · exact congrFun before ⟨j.val,early⟩
    · let k : Fin (suffix i) := ⟨j.val-(i.val+2),by
        have iw := i.isLt
        have jw := j.isLt
        unfold suffix
        omega⟩
      have read := congrFun after k
      have named : suffixPin i k = j := Fin.ext (by
        change i.val+2+(j.val-(i.val+2)) = j.val
        omega)
      change y (suffixPin i k) = x (suffixPin i k) at read
      rwa [named] at read

/-- All unchanged positions have identity in the original diagram. -/
private theorem read_localPair (d : CodeDiagram 2 2) (i : Fin n) :
    S.read (localPair d i) = localizeMatrix (adjacentWirePorts i) (S.read d) := by
  ext y x
  rw [localPair,read_castWord,Matrix.submatrix_apply,local_pair_split i y,local_pair_split i x]
  simp only [CodeDiagramSeed.read,codeWordKronecker_append,localizeMatrix_apply,equal_off_pair,Matrix.one_apply]
  by_cases left : y ∘ prefixPin i = x ∘ prefixPin i <;>
    by_cases right : y ∘ suffixPin i = x ∘ suffixPin i <;> simp [left,right]

variable (square : S.exchange * S.exchange = 1) (braid : SatisfiesAdjacentBraid S.exchange)

/-- A permutation of an original code word has a literal diagram. -/
theorem exists_permutationDiagram (σ : Perm (Fin (n+1))) :
    ∃ D : CodeDiagram (n+1) (n+1), S.read D = physicalExchangeRepresentation S.exchange square braid σ := by
  obtain ⟨letters,rfl,bound⟩ := Core.exists_adjacentTranspositionQuadraticWord n σ
  clear bound
  induction letters with
  | nil => exact ⟨.identity _,by simp [CodeDiagramSeed.read]⟩
  | cons i tail ih =>
    obtain ⟨D,read⟩ := ih
    refine ⟨.comp D (localPair .exchange i),?_⟩
    rw [CodeDiagramSeed.read,read_localPair,read,List.map_cons,List.prod_cons,map_mul]
    exact congrArg (· * _) (physicalExchangeRepresentation_swap S.exchange square braid i).symm

private theorem read_copiedPair (copy : CodeDiagramWord.CopyRead S) :
    S.read (.comp .mul (.adjoint .mul)) = coordinateEqualityProjection (C := C) (0 : Fin 2) 1 := by
  ext y x
  obtain ⟨⟨a,b⟩,rfl⟩ := (Fin.appendEquiv (α := C) 1 1).surjective y
  obtain ⟨⟨c,d⟩,rfl⟩ := (Fin.appendEquiv (α := C) 1 1).surjective x
  change (S.mulᴴ * S.mul) (Fin.append a b) (Fin.append c d) = _
  have point (u : Fin 1 → C) : star (if a = u ∧ b = u then (1 : ℂ) else 0) =
      if a = u ∧ b = u then 1 else 0 := by split <;> simp
  simp only [Matrix.mul_apply, Matrix.conjTranspose_apply, copy, point, ite_mul, zero_mul, one_mul]
  have same (u v : Fin 1 → C) : u 0 = v 0 ↔ u = v :=
    ⟨fun h => funext fun i => by simpa only [show i = 0 from Subsingleton.elim _ _] using h,
      fun h => congrFun h 0⟩
  unfold coordinateEqualityProjection
  simp only [Matrix.diagonal_apply, (Fin.appendEquiv (α := C) 1 1).apply_eq_iff_eq, Prod.mk.injEq]
  change (∑ u : Fin 1 → C, if a = u ∧ b = u then if c = u ∧ d = u then (1 : ℂ) else 0 else 0) =
    if a = c ∧ b = d then if a 0 = b 0 then 1 else 0 else 0
  simp only [same]
  rw [Finset.sum_eq_single a]
  · by_cases eq : a = b
    · subst b
      simp [eq_comm]
    · simp [eq,Ne.symm eq]
  · intro u _ different
    simp [Ne.symm different]
  · simp

variable {m : ℕ}

/-- The equality test itself is a literal diagram on the
selected ordered word of the native code. -/
theorem exists_copyPairTestDiagram (copy : CodeDiagramWord.CopyRead S)
    (self : S.exchangeᴴ = S.exchange)
    (fix : ∀ c x, S.exchange x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
    (i j : Fin (m+2)) : ∃ D : CodeDiagram (m+2) (m+2),
    S.read D = physicalCopyPairTest S.exchange square braid i j := by
  by_cases same : i = j
  · subst j
    exact ⟨.identity _,(physicalCopyPairTest_same S.exchange square braid _).symm⟩
  let source := adjacentWirePorts (0 : Fin (m+1))
  let target : Fin 2 → Fin (m+2) := ![i,j]
  have targetInjective : target.Injective := by
    intro a b equal
    fin_cases a <;> fin_cases b <;> simp_all [target]
  obtain ⟨σ,move⟩ := Perm.exists_extending_pair source target source.injective targetInjective
  have first : σ (firstOfPair m) = i := move 0
  have last : σ (secondOfPair m) = j := move 1
  obtain ⟨p,readP⟩ := S.exists_permutationDiagram square braid σ
  obtain ⟨q,readQ⟩ := S.exists_permutationDiagram square braid σ⁻¹
  let test := localPair (.comp .mul (.adjoint .mul)) (0 : Fin (m+1))
  have atFirst : S.read test = coordinateEqualityProjection (firstOfPair m) (secondOfPair m) := by
    dsimp only [test]
    rw [read_localPair,S.read_copiedPair copy,localizeMatrix_coordinateEqualityProjection]
    rfl
  refine ⟨.comp (.comp q test) p,?_⟩
  rw [← first,← last,← physicalCopyPairTest_covariant S.exchange square braid self fix σ,
    physicalCopyPairTest_first S.exchange square braid self fix]
  simp only [CodeDiagramSeed.read,readP,readQ,atFirst,conjugateByPermutation,Matrix.mul_assoc]

/-- Every COPY equality test has a positive integral trace on a
nonempty code. Transporting the pair preserves that trace. -/
theorem exists_posTrace_copyPairTest [Nonempty C] (i j : Fin (m+2)) :
    ∃ k : ℕ, 0 < k ∧ (physicalCopyPairTest S.exchange square braid i j).trace = (k : ℂ) := by
  by_cases same : i = j
  · subst j
    refine ⟨Fintype.card (Fin (m+2) → C),Fintype.card_pos,?_⟩
    rw [physicalCopyPairTest_same,Matrix.trace_one]
  · let kept := (Finset.univ : Finset (Fin (m+2) → C)).filter
      (fun x => x (firstOfPair m) = x (secondOfPair m))
    let colour : C := Classical.choice inferInstance
    have live : 0 < kept.card := Finset.card_pos.mpr ⟨fun _ => colour,by simp [kept]⟩
    refine ⟨kept.card,live,?_⟩
    unfold physicalCopyPairTest transportedPairTest
    rw [dite_eq_right same]
    generalize (Classical.choose _) = σ
    rw [conjugateByPermutation,Matrix.trace_mul_cycle,← map_mul,inv_mul_cancel,map_one,Matrix.one_mul]
    simp only [coordinateEqualityProjection,Matrix.trace_diagonal,kept,Finset.card_filter,Nat.cast_sum,
      Nat.cast_ite,Nat.cast_one,Nat.cast_zero]

end CodeDiagramSeed

end SymPlGH
