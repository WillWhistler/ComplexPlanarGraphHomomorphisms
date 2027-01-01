module

public import SymPlGH.Paper.PlainLengths.DetInts
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeTT
public import SymPlGH.Decision.Compile.Bal.OddCol.SizeMemsComp
public import SymPlGH.Decision.Compile.Bal.OddCol.CutDims

/-!
# The size integers of the odd column supply, at any admissible lengths

The integers of the library that bound the completed skeletons of the sorted odd branch and depend on the lengths of
the loop calculus, with the lengths as a parameter `Λ : OddLengths`:

* `oDmP`, `oWP`, `oSP`: the realized sizes of the cut table, the leaves of its presented objects and the letters of
  its strings, at `oddDmSL Λ.toOddLengths`, `oddWP Λ.toOddLengths` and `Λ.word`;
* `oTabP`, `oWaP`, `oN0P`, `oSlotXP`, `oSlotLtP`, `oGlP`, `oTLP`, `oGPP`, `oExtNP`, `oNMP`: the size parameters of
  the cut table, the slots, their entries, the grading part, the data of the extension and the listed membership maps;
  primitive recursive, the grading part and the extension computable (`oGPP_computable`, `oExtNP_computable`);
* `tlNorm_le_oTLP`, `length_le_oNMP`, `length_memList_cutGens_leP`, `le_oddDmSP`: the bounds of the library on the
  appended slots, the listed membership maps and the input letters at these integers.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OddCol

open CategoryTheory MonoidalCategory Idempotents Matrix
open SymPlGH.CompactOpening SymPlGH.ComplexDagger SymPlGH.IdempotentCompletion
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Pair SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Spaces.Graded SymPlGH.Decision.Loops SymPlGH.Decision.Loops.Cut
open SymPlGH.Decision.Compile.Bal.Graded SymPlGH.Decision.Compile.Bal.OddPal SymPlGH.Decision.Compile.Bal.Cols
open SymPlGH.Evaluation.Odd.Chains SymPlGH.Evaluation.Odd.Chains.BimCat PObj
open SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal SymPlGH.Decision.Branch SymPlGH.Decision.Run
open SymPlGH.Evaluation.Odd.Structure SymPlGH.Decision.Bounded SymPlGH.Algorithm.Language SymPlGH.Algorithm
open SymPlGH.Tensor.Symmetry

attribute [local instance] karoubiLinear
attribute [local instance] IdempotentCompletion.monoidal
attribute [local instance] CompactOpening.karoubi_monoidal_preadditive
attribute [local instance] CompactOpening.karoubi_monoidal_linear

universe u v

variable (Λ : PlainLengths)

/-- The chain length `2q + 2` of the alphabet letters: every plain wire is a range in fine strings of length at most
`2q + 2` (`alphabetCL_detector_le`). -/
def oAP (x : OddInts) : ℕ := 2 * oQ x + 2

theorem oAP_primrec' {α : Type} [Primcodable α] {f : α → OddInts} (hf : Primrec f) : Primrec fun a => oAP (f a) :=
  (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf)) (Primrec.const 2)).of_eq
    fun _ => rfl

/-! ### The integers -/

/-- **The realized sizes** of the letters and of the outer letters of the cut table. -/
def oDmP (x : OddInts) : ℕ := max (oDl x) (oddDmSL Λ.toOddLengths (oK x) (oL x) (oP x) (oK x))

/-- The letters of the presented objects: at least four. -/
def oWP (x : OddInts) : ℕ := max 4 (oddWP Λ.toOddLengths (oK x) (oL x) (oAP x))

/-- The letters of the strings and the exponents. -/
def oSP (x : OddInts) : ℕ := max (Λ.word (oK x) (oL x)) (max (oNF x) (oFB x))

/-- **The size parameters of the cut table**, at the bound `N` of the summands and input letters of the realization:
`2 + 2^(2q + 1)` letters of the shape, the outer letters, the sizes `oDmP Λ`, the factors, `N + 3k² + k` summands, input
letters and bridges, `oWP Λ` leaves and `oSP Λ` letters. -/
def oTabP (x : OddInts) (N : ℕ) : TabSz :=
  ⟨2 + 2 ^ (2 * oQ x + 1), 2 + (4 * oNF x + rulesB (oNF x) + 2 * (N + 3 * oK x ^ 2 + oK x)) + 2 * oK x, oDmP Λ x,
    oNF x, oFB x, N + 3 * oK x ^ 2 + oK x, oWP Λ x, oSP Λ x⟩

/-- The leaves of the answer summands of the decoding. -/
def oWaP (x : OddInts) (N : ℕ) : ℕ :=
  (oDA x + 4) * (2 + redB ((oDA x + 4) * ((oTabP Λ x N).S + 2))) *
    ((oTabP Λ x N).W + 2) ^ ((oDA x + 4) * ((oTabP Λ x N).S + 2) + 2)

/-- **The number of slots of the skeleton, the column part and the decoding slots** (hypothesis (S1)) at the skeleton
bound `B`. -/
def oN0P (x : OddInts) (B N : ℕ) : ℕ :=
  B + colPreB (oK x) (oTabN x + 1) (2 * oddGensN x.1 x.2.1 + 2 * x.2.1) (oddLeafN x + 1) +
    decPartB (oTabN x + 1) (oK x) (oDA x + 4) (GradTab.ansCardB (oTabP Λ x N).N (oTabP Λ x N).W (oTabP Λ x N).S (oDA x))
      (oWaP Λ x N) B

/-- **The bound on the rows and columns of the appended slots**: the column part, the decoding slots and the slots of
the graded table. -/
def oSlotXP (x : OddInts) (B N : ℕ) : ℕ :=
  (B + 1 + oQ x * oQ x + oQ x + (oDmP Λ x + 1) ^ (2 * oU x + 2 * x.2.1 + 3)) +
    (oQ x * oQ x + (oDmP Λ x + 1) * ((B + 1) ^ (2 + oWaP Λ x N * (B + 2)) *
      (oDmP Λ x + 1) ^ ((oTabP Λ x N).S * (oDA x + 4) + 2))) +
    (oDmP Λ x + 1) ^ ((oTabP Λ x N).W + (oTabP Λ x N).S + (oTabP Λ x N).fB + 4)

/-- The bound on the literal entries of the appended slots. -/
def oSlotLtP (x : OddInts) (B : ℕ) : ℕ := (B + oDmP Λ x) * (numC01 + 3)

/-- The number of slots of the graded table. -/
def oGlP (x : OddInts) (N : ℕ) : ℕ := offSB (oTabP Λ x N)

/-- **The size of the entries of the appended slots.** -/
def oTLP (x : OddInts) (B N : ℕ) : ℕ :=
  (oN0P Λ x B N + oGlP Λ x N) * (2 * oSlotXP Λ x B N + oSlotLtP Λ x B + 2)

/-- The size of the grading part. -/
def oGPP (x : OddInts) (B N : ℕ) : ℕ := gpB (oTabP Λ x N) (oN0P Λ x B N)

/-- **The size of the data of the extension** of a completed skeleton, the third argument of `oddExtB`
(hypothesis (S2)). -/
def oExtNP (x : OddInts) (B N : ℕ) : ℕ :=
  oTLP Λ x B N + oGPP Λ x B N + oCD x + oddCycN x.1 x.2.1 + oN0P Λ x B N

/-- **The number of the listed membership maps** (the integer `nM` of `oGlP Λ`) at the bound `N` of the summands of the
graded realization, with at most `nG` listed generators of at most `dG` leaves. -/
def oNMP (x : OddInts) (N nG dG : ℕ) : ℕ := memListB (oTabP Λ x N) nG dG + decMapsB (oTabP Λ x N) (oNG x) (oDA x)

/-- **The bound of the input letters, the bridges, the carriers and the reference is within `oddDmSL
Λ.toOddLengths`**: the objects `Z v̄` of the input letters contain the input letters. -/
theorem le_oddDmSP {k ℓ p : ℕ} (_hk : 0 < k) : max 1 p ^ (2 * k + 1) * k ≤ oddDmSL Λ.toOddLengths k ℓ p k := by
  refine le_trans ?_ ((le_max_right _ _).trans (le_max_right _ _))
  unfold inDimSL
  rw [Nat.mul_comm]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_right (le_max_left 1 p) (Nat.le_add_right _ _))

/-! ### Primitive recursion -/

section Prim

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid) {α : Type} [Primcodable α] {f : α → OddInts} (hf : Primrec f)
include hΛ hMem hf

theorem oDmP_primrec' : Primrec fun a => oDmP Λ (f a) :=
  (Primrec.nat_max.comp (oDl_primrec' hf) ((oddDmSL_primrec' hΛ) (oK_primrec' hf) (oL_primrec' hf) (oP_primrec' hf)
    (oK_primrec' hf))).of_eq fun _ => rfl

theorem oWP_primrec' : Primrec fun a => oWP Λ (f a) :=
  (Primrec.nat_max.comp (Primrec.const 4) ((oddWP_primrec' hΛ) (oK_primrec' hf) (oL_primrec' hf) (oAP_primrec'
      hf))).of_eq
    fun _ => rfl

theorem oSP_primrec' : Primrec fun a => oSP Λ (f a) :=
  (Primrec.nat_max.comp ((OddLengths.Valid.word_primrec' hΛ) (oK_primrec' hf) (oL_primrec' hf)) (Primrec.nat_max.comp
    (oNF_primrec' hf) (oFB_primrec' hf))).of_eq fun _ => rfl

variable {gB gN : α → ℕ}

theorem oWaP_primrec' : Primrec fun a => oWaP Λ (f a) (gN a) := by
  have hd := Primrec.nat_add.comp (oDA_primrec' hf) (Primrec.const 4)
  have hs := Primrec.nat_mul.comp hd (Primrec.nat_add.comp ((oSP_primrec' hΛ hMem) hf) (Primrec.const 2))
  exact (Primrec.nat_mul.comp (Primrec.nat_mul.comp hd (Primrec.nat_add.comp (Primrec.const 2) (redB_primrec' hs)))
    (primrec₂_natPow.comp (Primrec.nat_add.comp ((oWP_primrec' hΛ hMem) hf) (Primrec.const 2))
      (Primrec.nat_add.comp hs (Primrec.const 2)))).of_eq fun _ => rfl

theorem oN0P_primrec' (hB : Primrec gB) (hN : Primrec gN) : Primrec fun a => oN0P Λ (f a) (gB a) (gN a) := by
  have hT1 := Primrec.succ.comp (oTabN_primrec' hf)
  have hG := Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2) (oddGensN_primrec'
    (Primrec.fst.comp hf) (Primrec.fst.comp (Primrec.snd.comp hf)))) (Primrec.nat_mul.comp (Primrec.const 2)
      (Primrec.fst.comp (Primrec.snd.comp hf)))
  have hA := ansCardB_primrec' (oTabNN_primrec' hf hN) ((oWP_primrec' hΛ hMem) hf) ((oSP_primrec' hΛ hMem) hf)
      (oDA_primrec' hf)
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp hB (colPreB_primrec' (oK_primrec' hf) hT1 hG
    (Primrec.succ.comp (oddLeafN_primrec' hf)))) (decPartB_primrec' hT1 (oK_primrec' hf)
      (Primrec.nat_add.comp (oDA_primrec' hf) (Primrec.const 4)) hA ((oWaP_primrec' hΛ hMem) (gN := gN) hf) hB)).of_eq
          fun
          _ => rfl

theorem oSlotXP_primrec' (hB : Primrec gB) : Primrec fun a => oSlotXP Λ (f a) (gB a) (gN a) := by
  have hQ := oQ_primrec' hf
  have hD1 := Primrec.succ.comp ((oDmP_primrec' hΛ hMem) hf)
  have hB1 := Primrec.succ.comp hB
  have h1 := Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp hB1 (Primrec.nat_mul.comp hQ hQ)) hQ)
    (primrec₂_natPow.comp hD1 (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      (oU_primrec' hf)) (Primrec.nat_mul.comp (Primrec.const 2) (Primrec.fst.comp (Primrec.snd.comp hf))))
        (Primrec.const 3)))
  have h2 := Primrec.nat_add.comp (Primrec.nat_mul.comp hQ hQ) (Primrec.nat_mul.comp hD1 (Primrec.nat_mul.comp
    (primrec₂_natPow.comp hB1 (Primrec.nat_add.comp (Primrec.const 2) (Primrec.nat_mul.comp ((oWaP_primrec' hΛ hMem)
        (gN :=
        gN) hf)
      (Primrec.nat_add.comp hB (Primrec.const 2))))) (primrec₂_natPow.comp hD1 (Primrec.nat_add.comp
        (Primrec.nat_mul.comp ((oSP_primrec' hΛ hMem) hf) (Primrec.nat_add.comp (oDA_primrec' hf) (Primrec.const 4)))
        (Primrec.const 2)))))
  have h3 := primrec₂_natPow.comp hD1 (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_add.comp
    ((oWP_primrec' hΛ hMem) hf) ((oSP_primrec' hΛ hMem) hf)) (oFB_primrec' hf)) (Primrec.const 4))
  exact (Primrec.nat_add.comp (Primrec.nat_add.comp h1 h2) h3).of_eq fun _ => rfl

theorem oSlotLtP_primrec' (hB : Primrec gB) : Primrec fun a => oSlotLtP Λ (f a) (gB a) :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp hB ((oDmP_primrec' hΛ hMem) hf)) (Primrec.const (numC01 + 3))).of_eq
    fun _ => rfl

theorem oGlP_primrec' (hN : Primrec gN) :
    Primrec fun a => oGlP Λ (f a) (gN a) :=
  (offSB_primrec' (Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp
    (Primrec.const 2) (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf)))))
    (oTabNO_primrec' hf hN) ((oDmP_primrec' hΛ hMem) hf) (oNF_primrec' hf) (oFB_primrec' hf) (oTabNN_primrec' hf hN)
    ((oWP_primrec' hΛ hMem) hf) ((oSP_primrec' hΛ hMem) hf)).of_eq fun _ => rfl

theorem oTLP_primrec' (hB : Primrec gB) (hN : Primrec gN) :
    Primrec fun a => oTLP Λ (f a) (gB a) (gN a) :=
  (Primrec.nat_mul.comp (Primrec.nat_add.comp ((oN0P_primrec' hΛ hMem) hf hB hN) ((oGlP_primrec' hΛ hMem) hf hN))
    (Primrec.nat_add.comp (Primrec.nat_add.comp (Primrec.nat_mul.comp (Primrec.const 2)
      ((oSlotXP_primrec' hΛ hMem) (gN := gN) hf hB)) ((oSlotLtP_primrec' hΛ hMem) hf hB)) (Primrec.const 2))).of_eq
          fun _ => rfl

theorem oNMP_primrec' {gN gG gd : α → ℕ} (hN : Primrec gN) (hG : Primrec gG) (hd : Primrec gd) :
    Primrec fun a => oNMP Λ (f a) (gN a) (gG a) (gd a) := by
  have hT := Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf))))
  have hNN := oTabNN_primrec' hf hN
  exact (Primrec.nat_add.comp (memListB_primrec' (fO := fun a => 2 + (4 * oNF (f a) + rulesB (oNF (f a)) +
      2 * (gN a + 3 * oK (f a) ^ 2 + oK (f a))) + 2 * oK (f a)) (fD := fun a => oDmP Λ (f a)) hT (oNF_primrec' hf)
      (oFB_primrec' hf) hNN ((oWP_primrec' hΛ hMem) hf) ((oSP_primrec' hΛ hMem) hf) hG hd)
    (decMapsB_primrec' (fT := fun a => 2 + 2 ^ (2 * oQ (f a) + 1)) (fO := fun a => 2 + (4 * oNF (f a) +
      rulesB (oNF (f a)) + 2 * (gN a + 3 * oK (f a) ^ 2 + oK (f a))) + 2 * oK (f a)) (fD := fun a => oDmP Λ (f a))
      (fF := fun a => oNF (f a)) (fB := fun a => oFB (f a)) hNN ((oWP_primrec' hΛ hMem) hf) ((oSP_primrec' hΛ hMem) hf)
      (oNG_primrec' hf) (oDA_primrec' hf))).of_eq fun _ => rfl

end Prim

section Comp

variable {Λ} (hΛ : Λ.Valid) (hMem : Λ.MemValid) {α : Type} [Primcodable α] {f : α → OddInts} {gB gN : α → ℕ}
include hΛ hMem

theorem oGPP_computable' (hf : Primrec f) (hB : Primrec gB) (hN : Primrec gN) :
    Computable fun a => oGPP Λ (f a) (gB a) (gN a) := by
  have ht := Primrec.pair (Primrec.nat_add.comp (Primrec.const 2) (primrec₂_natPow.comp (Primrec.const 2)
    (Primrec.succ.comp (Primrec.nat_mul.comp (Primrec.const 2) (oQ_primrec' hf))))) (Primrec.pair
      (oTabNO_primrec' hf hN) (Primrec.pair ((oDmP_primrec' hΛ hMem) hf) (Primrec.pair (oNF_primrec' hf) (Primrec.pair
        (oFB_primrec' hf) (Primrec.pair (oTabNN_primrec' hf hN) (Primrec.pair ((oWP_primrec' hΛ hMem) hf) ((oSP_primrec'
            hΛ hMem) hf)))))))
  exact (gpB_computable.comp (Computable.pair ht.to_comp ((oN0P_primrec' hΛ hMem) hf hB hN).to_comp)).of_eq
    fun _ => rfl

theorem oExtNP_computable' (hf : Primrec f) (hB : Primrec gB) (hN : Primrec gN) :
    Computable fun a => oExtNP Λ (f a) (gB a) (gN a) :=
  (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp (Primrec.nat_add.to_comp.comp
    (Primrec.nat_add.to_comp.comp ((oTLP_primrec' hΛ hMem) hf hB hN).to_comp ((oGPP_computable' hΛ hMem) hf hB hN))
    (oCD_primrec' hf).to_comp) (oddCycN_primrec' (Primrec.fst.comp hf)
      (Primrec.fst.comp (Primrec.snd.comp hf))).to_comp) ((oN0P_primrec' hΛ hMem) hf hB hN).to_comp).of_eq fun _ => rfl

/-- **The size of the grading part is computable** in `(x, B, N)`. -/
theorem oGPP_computable : Computable fun p : OddInts × ℕ × ℕ => oGPP Λ p.1 p.2.1 p.2.2 :=
  (oGPP_computable' hΛ hMem) Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

/-- **The size of the data of the extension is computable** in `(x, B, N)`. -/
theorem oExtNP_computable : Computable fun p : OddInts × ℕ × ℕ => oExtNP Λ p.1 p.2.1 p.2.2 :=
  (oExtNP_computable' hΛ hMem) Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.snd.comp Primrec.snd)

/-- **The number of the listed membership maps is primitive recursive** in `(x, N, nG, dG)`. -/
theorem oNMP_primrec : Primrec fun p : OddInts × ℕ × ℕ × ℕ => oNMP Λ p.1 p.2.1 p.2.2.1 p.2.2.2 :=
  (oNMP_primrec' hΛ hMem) Primrec.fst (Primrec.fst.comp Primrec.snd) (Primrec.fst.comp (Primrec.snd.comp Primrec.snd))
    (Primrec.snd.comp (Primrec.snd.comp Primrec.snd))

end Comp

section Table

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K} {G : BimFunctor d F}
  {κ : Type} [Fintype κ] {R : κ → C} {D : Bool → C} {z : C} {O : List (BimCat F)}
  {Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y)}

local notation "TT" => genWordCat (BalObj.monoidalDagger (extA G R D z O)) (listedGens (extGens G R D z O Gs))

namespace GradTab

variable (T : GradTab G R D z O Gs) (hci : T.CutIns) {P : TabSz}

/-- **The listed membership maps at the integers of the code** (the integer `nM` of `oGlP Λ`): those of a graded table
within `oTabP Λ x N` and of the answer tests of at most `oNG x` original generators whose words have cut paths of at
most `oDA x + 4` letters number at most `oNMP Λ x N nG dG`. -/
theorem length_le_oNMP {x : OddInts} {N : ℕ} (hH : T.Sizes (oTabP Λ x N)) (hκ : 2 + Fintype.card κ ≤ (oTabP Λ x N).nT)
    {nG dG : ℕ} (hGn : Gs.length ≤ nG) (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG)
    (gens : List (OrigGen G R D z O)) (hgn : gens.length ≤ oNG x)
    (hgl : ∀ og ∈ gens, (Cut.flatW (rnest og.lx)).length ≤ oDA x + 4 ∧
      (Cut.flatW (rnest og.ly)).length ≤ oDA x + 4) :
    (T.memList ++ T.decMaps hci gens).length ≤ oNMP Λ x N nG dG := by
  unfold oNMP
  rw [List.length_append]
  exact Nat.add_le_add (T.length_memList_le hH hκ hGn hGs) (T.length_decMaps_le hci hH gens hgn hgl)

end GradTab

end Table

section Supply

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)

/-- **The listed membership maps of the odd column supply** (the integer `nM` of `oGlP Λ`): those of a graded table
within `oTabP Λ x N` and of the answer tests of the original generators of the column table number at most
`oNMP Λ x N nG dG`, with at most `nG` listed generators of at most `dG` leaves. -/
theorem length_memList_cutGens_leP (hk : 0 < F.k) {N nG dG : ℕ} (hH : T.Sizes (oTabP Λ x N))
    (hκ : 2 + Fintype.card κ ≤ (oTabP Λ x N).nT) (hGn : Gs.length ≤ nG)
    (hGs : ∀ g ∈ Gs, (leaves g.1).length + (leaves g.2.1).length ≤ dG) (hmom : NormMoments w) (hwn : w.n ≤ x.1)
    (hm : I.m ≤ oddLeafN x) :
    (T.memList ++ T.decMaps hci (cutGens Od G₀ e R D z Gs gc inp I UB hz hO2 RT)).length ≤ oNMP Λ x N nG dG := by
  refine (T.length_le_oNMP Λ) hci hH hκ hGn hGs _
    (length_cutGens_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT hmom hwn hm) fun og hog => ?_
  have h := cutGens_len Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk og hog
  have h2 : 3 * oddTableU (oddTableQ x.1 x.2.1) x.2.1 x.2.2.1 + 3 ≤ oDA x + 4 := by
    unfold oDA oQ oddWordLen
    omega
  constructor <;> omega

end Supply

section Completion

variable {C : Type u} [Category.{v} C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
  {K : Type} [Ring K] [Algebra ℂ K] [StarRing K] {F : RefFrobenius K}
  (Od : OddDetectorData d) (G₀ : BimFunctor d F)
  (e : 𝟙_ (NaturalComponent Od.Xs Od.gens) ⟶ 𝟙_ (NaturalComponent Od.Xs Od.gens))
  [Fact (UnitProj (tcDagger Od.Xs Od.gens) e)]
  {κ : Type} [Fintype κ] (R : κ → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (D : Bool → TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (z : TargetRanges (symDagger (tcDagger Od.Xs Od.gens) e))
  (Gs : List (Σ X Y : Word (Bool ⊕ κ), real (gl R D) X ⟶ real (gl R D) Y))
  (gc : GradedChecks (d := DaggerKaroubi.monoidalDagger (symDagger (naturalDagger Od.Xs) e.hom))
    (symMoveGens e R D (listedGens Gs)))
  (inp : GradedInputs (symMoveGens e R D (listedGens Gs)) gc) [Fintype inp.ι]
  {x : OddInts} {c : SheetCode} {w : PrimCert} (I : OddColumnInputs x c w Od G₀)
  (UB : UnitBridges (DaggerKaroubi.monoidalDagger (naturalDagger Od.Xs))
    (𝟙 (𝟙_ (TargetRanges (naturalDagger Od.Xs)))))
  (hz : 𝟙 z = 0)
  (hO2 : 2 ≤ (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))).length)
  (RT : I.RealTable)
  (T : GradTab (tcSymReal Od G₀ e) R D z
    (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB))) Gs)
  (hci : T.CutIns)
  (hk : 0 < F.k) (N₀ : ℕ) {prm : PairInts} {bnd : SkelInts → ℕ} (s₀ : Shape) (A₀ : ℕ → FM)
  (hF : SkelFacts (tcSymReal Od G₀ e) R D hz prm bnd (oddDecl I.cc I.iota) Gs s₀ A₀)

local notation "TL" => tlOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "CP" => colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀
local notation "DP" => decPart Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF
local notation "LAY" => colLayOf Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hk N₀ s₀
local notation "CT" => CarrierLetters.flatTab RT
  (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl rfl) hk
local notation "CW" => carrierWord (tcSymReal Od G₀ e) R D z

/-- **The entries of the appended slots of a completion are within `oTLP Λ x B N`** for a skeleton within `B`, a
graded table within `oTabP Λ x N`, and the column table and the decoding within the integers of `x`. -/
theorem tlNorm_le_oTLP {dd LL B N : ℕ} (hW : ∀ h ∈ oddDecl I.cc I.iota, h.Within dd LL) (hB : bnd prm.skel ≤ B)
    (hH : T.Sizes (oTabP Λ x N)) (hq : litQ I.cc ≤ oQ x) (hU : ∀ a ∈ (CT).cols, a.1.length ≤ oU x)
    (hrc : ∀ dd', (rowCodes I.cc (ofOuter (G := tcSymReal Od G₀ e) (R := R) (D := D) (hz := hz) I.D I.Gw hO2 rfl
      rfl).cL (CT).cols dd').length ≤ 2 * oU x + 2)
    (hE : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p : List T.br.I),
      (GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).length ≤ oDA x + 4)
    (hWa : ∀ y ∈ (LAY).2.1, ∀ (i k : T.br.I) (p q : List T.br.I),
      p.length = (Cut.flatW (rnest (CW y.2))).length - 1 →
      q.length = (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))).length - 1 →
      ∀ h : (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
        ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW y.2))) i k p).map hci.ιc))).map (FactorsC.cl T.gc.Φ))).2 =
        (reducePath T.fac ((nstr T.gc T.inp (inWord T.gc T.inp
          ((GradRd.cutLsI T.br (Cut.flatW (rnest (CW (LAY).toRows.2.2.1))) i k q).map hci.ιc))).map
            (FactorsC.cl T.gc.Φ))).2,
      (∀ u, wleaves ((T.ansSrc (T.ansPaths h)).P u) ≤ oWaP Λ x N) ∧
        ∀ v, wleaves ((T.ansTgt (T.ansPaths h)).P v) ≤ oWaP Λ x N)
    (hN : s₀.mats.length + ((CP) ++ (DP)).length ≤ N₀) (hN0 : N₀ ≤ oN0P Λ x B N) :
    tyNorm (.list Bal.Prog.slotT) ((TL).map DSlot.entry) ≤ oTLP Λ x B N := by
  have hstrip : tyMax Bal.Prog.shapeT (Shape.strip s₀) ≤ B := (hF.within hW).1.trans hB
  have hkd : s₀.kdim ≤ B := (strip_bounds hstrip).2.1
  have hdm : ∀ c, (extData (tcSymReal Od G₀ e) R D hz
      (natOuter Od G₀ (fun b => I.Gw.obj (I.D.letter b)) (gOb Od e R D Gs gc inp (brObs Od UB)))).dimU c ≤ oDmP Λ x :=
    T.dimU_le hz hH
  have hLt1 : s₀.kdim * (numC01 + 3) ≤ oSlotLtP Λ x B := Nat.mul_le_mul_right _ (by omega)
  have hLt2 : (oTabP Λ x N).Dm * (numC01 + 3) ≤ oSlotLtP Λ x B := Nat.mul_le_mul_right _ (by
    show oDmP Λ x ≤ B + oDmP Λ x
    omega)
  have hq2 : litQ I.cc * litQ I.cc ≤ oQ x * oQ x := Nat.mul_le_mul hq hq
  have hCP : ∀ h ∈ CP, SlotLe (oSlotXP Λ x B N) (oSlotLtP Λ x B) h := fun h hh =>
    (slotLe_colTl (CT) hdm hq (le_of_eq I.period_eq.symm) hU hrc s₀.kdim (s₀.trL A₀) h hh).mono
      (by unfold oSlotXP; omega) hLt1
  have hDP : ∀ h ∈ DP, SlotLe (oSlotXP Λ x B N) (oSlotLtP Λ x B) h := fun h hh =>
    (T.slotLe_decTl hz hci hF hk (basisOK_colPre Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀ A₀) hdm
      (cdim_le_of_strip hstrip) (Be := B + 1) (by omega)
      (fun e he => (eall_tok_le hstrip he).trans (Nat.le_succ B)) hH.strV (litQ I.cc * litQ I.cc) (CT).dec
      (colVal Od G₀ e R D z Gs gc inp I UB hz hO2 RT hk s₀) (LAY).2.1 (LAY).toRows.2.2.1 hE hWa h hh).mono
      (by unfold oSlotXP; simp only [show B + 1 + 1 = B + 2 from rfl]; omega) (Nat.zero_le _)
  have hGT : ∀ h ∈ GradTab.gtlOf T hz F.k [], SlotLe (oSlotXP Λ x B N) (oSlotLtP Λ x B) h :=
    fun h hh => (T.slotLe_gtlOf hz hH [] h hh).mono
      (by unfold oSlotXP; simp only [show (oTabP Λ x N).Dm = oDmP Λ x from rfl]; omega) hLt2
  have hGl : (GradTab.gtlOf T hz F.k []).length ≤ oGlP Λ x N := by
    rw [GradTab.length_gtlOf]
    have h1 := T.offS_le hH hH.k
    unfold oGlP
    simpa using h1
  refine (tlNorm_le Od G₀ e R D z Gs gc inp I UB hz hO2 RT T hci hk N₀ s₀ A₀ hF hCP hDP hGT hGl hN).trans ?_
  unfold oTLP
  exact Nat.mul_le_mul_right _ (by omega)

end Completion

end SymPlGH.Decision.Compile.Bal.OddCol
