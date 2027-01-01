module

public import SymPlGH.Problem.Marked.MarkedCodeSupportClosure
public import SymPlGH.Problem.Marked.MarkedSupportedSerialPowers
public import SymPlGH.Core.Code.CodeDiagramPassageNaturality
public import SymPlGH.Literature.CodeDiagramWordCopyAlgebra

/-!
# Literal code diagrams in a neutral graph palette

Parallel placement uses the ordered physical and logical cuts.
An identity on the code is placed as its physical range
projector. Reflection uses the prescribed field conjugation.
-/

@[expose] public section

noncomputable section

namespace SymPlGH.TwoSorted

open SymPlGH
open scoped Matrix

variable {l r width : ℕ} {P : Presentation l r} {R : ResiduePalette P} {side : Bool}
  {I : Type} [Fintype I] [DecidableEq I] {embed : P.field.K →+* ℂ}

local notation "Colour" => Fin l ⊕ Fin r
local notation "K" => CodeWordIndex I
local notation "JType" => fun a : ℕ => Matrix (Fin (width * a) → Colour) (K a) ℂ

/-- The two ordered inclusions in the concatenated code basis. -/
def concatenateInclusions {a b : ℕ} (J : JType a) (L : JType b) : JType (a + b) :=
  (SupportedNeutralOperator.appendInclusion J L).submatrix
    (fun x => x ∘ Fin.cast (Nat.mul_add width a b).symm) (Fin.appendEquiv a b).symm

def tensorSupportedWords {a b c d : ℕ} {Ja : JType a} {Jb : JType b}
    {Jc : JType c} {Jd : JType d} {f : CodeWordMatrix I a b} {g : CodeWordMatrix I c d}
    (F : SupportedNeutralOperator (R := R) (side := side) embed Ja Jb f)
    (G : SupportedNeutralOperator (R := R) (side := side) embed Jc Jd g) :
    SupportedNeutralOperator (R := R) (side := side) embed
      (concatenateInclusions Ja Jc) (concatenateInclusions Jb Jd) (codeWordKronecker f g) :=
  ((F.parallel G).reindex (Fin.appendEquiv a c).symm (Fin.appendEquiv b d).symm).castArity
    (Nat.mul_add width a c) (Nat.mul_add width b d)

/-- The native placements of the finite diagram alphabet on one
neutral shore, with its actual physical tensor chart. -/
structure NativeCodeDiagramPlacement (R : ResiduePalette P) (side : Bool) (width : ℕ)
    (embed : P.field.K →+* ℂ) (S : CodeDiagramSeed I) where
  inclusion : (a : ℕ) → Matrix (Fin (width * a) → Colour) (K a) ℂ
  isometric : ∀ a, (inclusion a)ᴴ * inclusion a = 1
  concatenate : ∀ a b, concatenateInclusions (inclusion a) (inclusion b) = inclusion (a + b)
  empty : SupportedNeutralOperator (R := R) (side := side) embed (inclusion 0) (inclusion 0) 1
  projector : SupportedNeutralOperator (R := R) (side := side) embed (inclusion 1) (inclusion 1) 1
  mul : SupportedNeutralOperator (R := R) (side := side) embed (inclusion 2) (inclusion 1) S.mul
  unit : SupportedNeutralOperator (R := R) (side := side) embed (inclusion 0) (inclusion 1) S.unit
  vacuum : SupportedNeutralOperator (R := R) (side := side) embed (inclusion 0) (inclusion 1) S.vacuum
  exchange : SupportedNeutralOperator (R := R) (side := side) embed (inclusion 2) (inclusion 2) S.exchange

namespace NativeCodeDiagramPlacement

variable {S : CodeDiagramSeed I} (B : NativeCodeDiagramPlacement R side width embed S)

/-- The identity operator of width `a`. -/
def identityWord (a : ℕ) :
    SupportedNeutralOperator (R := R) (side := side) embed (B.inclusion a) (B.inclusion a)
      (1 : CodeWordMatrix I a a) := by
  induction a with
  | zero => exact B.empty
  | succ a shorter =>
    simpa only [B.concatenate, codeWordKronecker_one] using tensorSupportedWords shorter B.projector

variable (M : MarkedMirrorPlacement R) (conj : P.field.K →+* P.field.K)
  (edge : ∀ x y, P.block x y ^ (M.period - 1) = conj (P.block x y))
  (left : ∀ m x, P.leftFields.get (M.leftLabel m) x = conj (P.leftFields.get m x))
  (right : ∀ m y, P.rightFields.get (M.rightLabel m) y = conj (P.rightFields.get m y))
  (complexConj : ∀ x, embed (conj x) = star (embed x))

/-- Place a literal diagram, with the original scalar and both
physical inclusions at its ordered boundary. -/
def realize {a b : ℕ} (D : CodeDiagram a b) :
    SupportedNeutralOperator (R := R) (side := side) embed (B.inclusion a) (B.inclusion b) (S.read D) := by
  induction D with
  | identity a => exact B.identityWord a
  | mul => exact B.mul
  | unit => exact B.unit
  | vacuum => exact B.vacuum
  | exchange => exact B.exchange
  | comp f g F G => exact F.series G (B.isometric _)
  | tensor f g F G =>
    change SupportedNeutralOperator embed _ _ (codeWordKronecker (S.read f) (S.read g))
    simpa only [B.concatenate] using tensorSupportedWords F G
  | adjoint f F => exact F.adjoint M conj edge left right complexConj

end NativeCodeDiagramPlacement

end SymPlGH.TwoSorted
