module

public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuLeftSignatureSubstitution
public import SymPlGH.Bridge.BooleanCSPCaiFu.BooleanCSPCaiFuEvenSourceZeroFace
public import SymPlGH.Bridge.BooleanCSPCaiFuActual.BooleanCSPCaiFuActualTernaryParityTransfer

/-!
# Three actual low-arity even-parity resources

An actual left EQ₄, right equality, right zero pin, and right ternary
parity boundary produce the three left EQᶜ resources used by the
even-vacuum normalization. The appended signatures can then be
removed one at a time by the costed substitution.
-/

@[expose] public section

namespace SymPlGH.Bridge

open SymPlGH.Statement SymPlGH.Core.CaiFu
open SymPlGH.Reduction.Exact

variable {K : Type} [Field K] {palette : Palette K 2}

/-- Actual left boundaries for the three low-arity even-parity
signatures, with unit normalization in the original field. -/
structure CaiFuActualLowParityResources (palette : Palette K 2) where
  zero : PaletteFormalBoundary palette (fun _ : Fin 1 => true)
  binary : PaletteFormalBoundary palette (fun _ : Fin 2 => true)
  ternary : PaletteFormalBoundary palette (fun _ : Fin 3 => true)
  zero_table : zero.sourceValue =
    (caiFuEvenParitySignature (F := K) 1).table
  binary_table : binary.sourceValue =
    (caiFuEvenParitySignature (F := K) 2).table
  ternary_table : ternary.sourceValue =
    (caiFuEvenParitySignature (F := K) 3).table

/-- Build all three actual left resources from the physical source
gates, without extending the palette or changing coefficients. -/
noncomputable def caiFuActualLowParityResources
    (eqFour : PaletteFormalBoundary palette (fun _ : Fin 4 => true))
    (rightEq : PaletteFormalBoundary palette (fun _ : Fin 2 => false))
    (rightZero : PaletteFormalBoundary palette (fun _ : Fin 1 => false))
    (rightParity : PaletteFormalBoundary palette (fun _ : Fin 3 => false))
    (hfour : eqFour.sourceValue = (caiFuCopySignature (F := K) 4).table)
    (hright : ∀ x y : Fin 2, rightEq.sourceValue ![x,y] =
      if x = y then 1 else 0)
    (hzero : ∀ x : Fin 2, rightZero.sourceValue ![x] =
      if x = 0 then 1 else 0)
    (hparity : rightParity.sourceValue =
      (caiFuEvenParitySignature (F := K) 3).table) :
    CaiFuActualLowParityResources palette where
  zero := caiFuEvenSourceLeftZeroPin eqFour rightEq rightZero
  binary := caiFuEvenDiagonalCopyPair eqFour rightEq
  ternary := caiFuActualLeftTernaryOfRight
    (caiFuTernaryParityTransferCaps eqFour rightEq hfour hright)
    rightParity
  zero_table := by
    funext bits
    have hbits : bits = ![bits 0] := by
      funext i
      fin_cases i
      rfl
    rw [hbits]
    have hconstant : (![bits 0] : Fin 1 → Fin 2) =
        (fun _ => bits 0) := by
      funext i
      fin_cases i
      rfl
    rw [hconstant]
    have hmod : ((bits 0).val % 2 = 0) = (bits 0 = 0) := by
      rw [Nat.mod_eq_of_lt (bits 0).isLt]
      apply propext
      constructor
      · intro h
        apply Fin.ext
        exact h
      · intro h
        simp [h]
    simpa [caiFuEvenParitySignature, booleanHammingWeight,
      Fin.sum_univ_one, hmod] using
      caiFuEvenSourceLeftZeroPin_value eqFour rightEq rightZero
        hfour hright hzero (bits 0)
  binary_table := by
    funext bits
    have hbits : bits = ![bits 0,bits 1] := by
      funext i
      fin_cases i <;> rfl
    rw [hbits]
    rw [caiFuEvenDiagonalCopyPair_unit eqFour rightEq hfour hright]
    generalize hx : bits 0 = x
    generalize hy : bits 1 = y
    fin_cases x <;> fin_cases y <;>
      simp [caiFuEvenParitySignature, booleanHammingWeight,
        Fin.sum_univ_two]
  ternary_table := by
    funext bits
    exact (caiFuActualLeftTernaryOfRight_value
      (caiFuTernaryParityTransferCaps eqFour rightEq hfour hright)
      rightParity bits).trans (congrFun hparity bits)

/-- The fixed three-signature extension used to name the actual
resources while executing the normalization proof. -/
def caiFuLowParityPresentation (P : Presentation 2) : Presentation 2 :=
  (((P.extend [caiFuEvenParitySignature (F := P.K) 1] []).extend
    [caiFuEvenParitySignature (F := P.K) 2] []).extend
    [caiFuEvenParitySignature (F := P.K) 3] [])

theorem caiFuLowParity_get_one (P : Presentation 2) :
    (caiFuLowParityPresentation P).palette.left.get
      ⟨P.palette.left.length, by
        simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend]⟩ =
      caiFuEvenParitySignature (F := P.K) 1 := by
  simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend,
    List.get_eq_getElem]

theorem caiFuLowParity_get_two (P : Presentation 2) :
    (caiFuLowParityPresentation P).palette.left.get
      ⟨P.palette.left.length + 1, by
        simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend]⟩ =
      caiFuEvenParitySignature (F := P.K) 2 := by
  simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend,
    List.get_eq_getElem]

theorem caiFuLowParity_get_three (P : Presentation 2) :
    (caiFuLowParityPresentation P).palette.left.get
      ⟨P.palette.left.length + 2, by
        simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend]⟩ =
      caiFuEvenParitySignature (F := P.K) 3 := by
  simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend,
    List.get_eq_getElem]

def lowParityZeroPinOfGet
    (pal : Palette K 2) (label : Fin pal.left.length)
    (sig : Statement.Signature K 2)
    (hget : pal.left.get label = sig)
    (harity : sig.arity = 1)
    (htable : ∀ state : Fin 2,
      sig.table (![state] ∘ Fin.cast harity) =
        if state = 0 then 1 else 0) :
    CaiFuZeroPinResource pal := by
  cases hget
  exact ⟨label, harity, htable⟩

def lowParityGateOfGet
    (pal : Palette K 2) (label : Fin pal.left.length)
    (sig : Statement.Signature K 2) (arity : ℕ)
    (hget : pal.left.get label = sig)
    (harity : sig.arity = 1 + arity)
    (htable : ∀ output middle,
      sig.table
        ((Fin.append ![output] (middle ∘ Fin.revPerm)) ∘
          Fin.cast harity) =
        if (booleanHammingWeight middle + output.val) % 2 = 0
          then 1 else 0) :
    CaiFuEvenParityGateResource pal arity := by
  cases hget
  exact ⟨label, harity, htable⟩

/-- The first appended left label is the literal unit zero pin. -/
def caiFuLowParityZeroPin (P : Presentation 2) :
    CaiFuZeroPinResource (caiFuLowParityPresentation P).palette := by
  let label : Fin (caiFuLowParityPresentation P).palette.left.length :=
    ⟨P.palette.left.length, by
      simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend]⟩
  have hget : (caiFuLowParityPresentation P).palette.left.get label =
      caiFuEvenParitySignature (F := P.K) 1 :=
    caiFuLowParity_get_one P
  apply lowParityZeroPinOfGet (caiFuLowParityPresentation P).palette
    label (caiFuEvenParitySignature 1) hget rfl
  intro state
  fin_cases state <;>
    simp [caiFuEvenParitySignature, booleanHammingWeight]

/-- The second appended label is the literal left binary equality
used by the D-squared pair trace. -/
def caiFuLowParityBinaryGate (P : Presentation 2) :
    CaiFuEvenParityGateResource (caiFuLowParityPresentation P).palette 1 := by
  let label : Fin (caiFuLowParityPresentation P).palette.left.length :=
    ⟨P.palette.left.length + 1, by
      simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend]⟩
  have hget : (caiFuLowParityPresentation P).palette.left.get label =
      caiFuEvenParitySignature (F := P.K) 2 :=
    caiFuLowParity_get_two P
  apply lowParityGateOfGet (caiFuLowParityPresentation P).palette
    label (caiFuEvenParitySignature 2) 1 hget rfl
  intro output middle
  change (caiFuEvenParitySignature (F := P.K) 2).table
    (Fin.append ![output] (middle ∘ Fin.revPerm)) = _
  exact
    caiFuEvenParitySignature_readout (F := P.K) 1 output middle

/-- The third appended label is the literal left ternary parity
gate used by the binary terminal and adjacent-pair flip. -/
def caiFuLowParityTernaryGate (P : Presentation 2) :
    CaiFuEvenParityGateResource (caiFuLowParityPresentation P).palette 2 := by
  let label : Fin (caiFuLowParityPresentation P).palette.left.length :=
    ⟨P.palette.left.length + 2, by
      simp [caiFuLowParityPresentation, Presentation.extend, Palette.extend]⟩
  have hget : (caiFuLowParityPresentation P).palette.left.get label =
      caiFuEvenParitySignature (F := P.K) 3 :=
    caiFuLowParity_get_three P
  apply lowParityGateOfGet (caiFuLowParityPresentation P).palette
    label (caiFuEvenParitySignature 3) 2 hget rfl
  intro output middle
  change (caiFuEvenParitySignature (F := P.K) 3).table
    (Fin.append ![output] (middle ∘ Fin.revPerm)) = _
  exact
    caiFuEvenParitySignature_readout (F := P.K) 2 output middle

/-- Costed removal of the three named low-arity parity signatures.
Each intermediate query substitutes the corresponding actual boundary
from the original palette, lifted through the earlier extensions. -/
noncomputable def caiFuActualLowParityStructuredFiniteQuery
    (P : Presentation 2)
    (resources : CaiFuActualLowParityResources P.palette) :
    StructuredFiniteQuery
      (planeInputBitEncoding (caiFuLowParityPresentation P))
      (planeInputBitEncoding P)
      (valueBitEncoding P) (valueBitEncoding P)
      (planarHolantTarget (caiFuLowParityPresentation P))
      (planarHolantTarget P) := by
  let s1 := caiFuEvenParitySignature (F := P.K) 1
  let s2 := caiFuEvenParitySignature (F := P.K) 2
  let s3 := caiFuEvenParitySignature (F := P.K) 3
  let P1 := P.extend [s1] []
  let P2 := P1.extend [s2] []
  let first := caiFuLeftSignatureStructuredFiniteQuery P s1
    resources.zero 1 one_ne_zero (by
      intro bits
      change resources.zero.sourceValue bits =
        1 * (caiFuEvenParitySignature (F := P.K) 1).table bits
      simpa using congrFun resources.zero_table bits)
  let second := caiFuLeftSignatureStructuredFiniteQuery P1 s2
    (resources.binary.extend [s1] []) 1 one_ne_zero (by
      intro bits
      change (resources.binary.extend [s1] []).sourceValue bits =
        1 * (caiFuEvenParitySignature (F := P.K) 2).table bits
      simpa using congrFun resources.binary_table bits)
  let third := caiFuLeftSignatureStructuredFiniteQuery P2 s3
    ((resources.ternary.extend [s1] []).extend [s2] []) 1 one_ne_zero (by
      intro bits
      change ((resources.ternary.extend [s1] []).extend [s2] []).sourceValue bits =
        1 * (caiFuEvenParitySignature (F := P.K) 3).table bits
      simpa using congrFun resources.ternary_table bits)
  exact first.comp (second.comp third)

end SymPlGH.Bridge
