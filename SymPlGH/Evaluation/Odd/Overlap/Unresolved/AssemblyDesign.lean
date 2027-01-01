module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.AssemblySteps

/-!
# The complex assembly in three steps

Theorem 15.22.

`ComplexAssemblyStatement` follows from three statements (`complexAssembly_of`):

* `SiteSplitStatement`: every site spin space is identified, by an even unitary with algebraic
  entries, with an ordered product of slot spaces (`SiteSplit`): one slot for each unlabelled
  factor (its spin space for matrix type, its even matrix space for queer type), one labelled slot
  carrying the labelled factors and the odd generators of the queer factors, and spin-one padding.
* `TransportStatement` (T): read through these identifications, every block spinor is a scalar
  times a Koszul-signed product of pair spinors on two unlabelled slots and one spinor on the
  labelled and padding slots of its block, the latter with the modulus property for projective
  group bases of the labelled slots (`SlotData`).
* `SlotCoordinateStatement` (C): with the coordinates of `CoordinateStatement` on the labelled slots
  this is complex terminal data (`ComplexTerminal`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Structure

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open GradedDensity (SpinIdx idxList tot)
open scoped BigOperators ComplexOrder

variable {L : ExactFieldPresentation} {S : SiteAlphabet}

/-- The graded embedding, at position `j` of a word of slot types, of an operator `y` of the slot
type `f` (indexed by natural numbers): its even part with parity `0`, its odd part with parity `1`. -/
def slotEmbed {S' : SiteAlphabet} (w : List (Fin S'.types)) (j : ℕ) (f : Fin S'.types)
    (y : ℕ → ℕ → ℂ) : Matrix (SpinIdx S' w) (SpinIdx S' w) ℂ :=
  embedH w j 0 (fun a b => if S'.parity f a + S'.parity f b = 0 then y a b else 0) +
    embedH w j 1 (fun a b => if S'.parity f a + S'.parity f b = 1 then y a b else 0)

/-- Conjugation `x ↦ W^* x W` by a rectangular matrix. -/
def cnjBy {m n : Type} [Fintype m] [Fintype n] (W : Matrix m n ℂ) (x : Matrix m m ℂ) :
    Matrix n n ℂ :=
  Wᴴ * x * W

/-- A factor of a site is unlabelled when it has no line code. -/
def Unlab {conj : L.K →+* L.K} {C : ActualCollection L S conj} {t : Fin S.types}
    (F : SiteFactorization C t) (i : Fin F.m) : Prop :=
  ¬ HasLineCode C t (F.factor i)

/-- **The spin-level identification of the sites** (Theorem 15.22). For every site type
`t` an even unitary `W t` with algebraic entries identifies the spin space with the ordered product
of the slot spaces `factor t j`, operators `x` going to `W^* x W`; distinct slots of all sites have
distinct slot types. The unlabelled factor `i` sits on the slot `slot t i`: a factor of
matrix type is carried onto the operators of its slot; a factor of queer type onto the operators
`y + y' c` with `y, y'` operators of its (even) slot and `c` an odd self-adjoint unitary of the
labelled slot `rslot` with algebraic entries, the odd generators of distinct queer factors
anticommuting. The labelled
factors are carried into the operators of the labelled slot. The other slots have spin one. -/
structure SiteSplit {conj : L.K →+* L.K} (C : ActualCollection L S conj)
    (F : ∀ t, SiteFactorization C t) where
  S' : SiteAlphabet
  width : ℕ
  factor : Fin S.types → Fin width → Fin S'.types
  factor_injective : ∀ t j t' j', factor t j = factor t' j' → t = t' ∧ j = j'
  W : (t : Fin S.types) → Matrix (Fin (S.spin t)) (SpinIdx S' (List.ofFn (factor t))) ℂ
  unitary : ∀ t, (W t)ᴴ * W t = 1 ∧ W t * (W t)ᴴ = 1
  even : ∀ t a y, W t a y ≠ 0 → S.parity t a.val = tot y
  algebraic : ∀ t a y, IsAlgebraic ℚ (W t a y)
  rslot : Fin width
  slot : (t : Fin S.types) → Fin (F t).m → Fin width
  queer : (t : Fin S.types) → Fin (F t).m → Bool
  odd : (t : Fin S.types) → Fin (F t).m → ℕ → ℕ → ℂ
  slot_ne : ∀ t i, Unlab (F t) i → slot t i ≠ rslot
  slot_inj : ∀ t i i', Unlab (F t) i → Unlab (F t) i' → slot t i = slot t i' → i = i'
  pad : ∀ t j, j ≠ rslot → (∀ i, Unlab (F t) i → slot t i ≠ j) → S'.spin (factor t j) = 1
  matrix_slot : ∀ t i, Unlab (F t) i → queer t i = false →
    cnjBy (W t) '' ((F t).factor i).carrier =
      Set.range (slotEmbed (List.ofFn (factor t)) (slot t i) (factor t (slot t i)))
  queer_even : ∀ t i, Unlab (F t) i → queer t i = true →
    ∀ a, a < S'.spin (factor t (slot t i)) → S'.parity (factor t (slot t i)) a = 0
  queer_slot : ∀ t i, Unlab (F t) i → queer t i = true →
    cnjBy (W t) '' ((F t).factor i).carrier =
      {z | ∃ y y' : ℕ → ℕ → ℂ, z = slotEmbed (List.ofFn (factor t)) (slot t i) (factor t (slot t i)) y +
        slotEmbed (List.ofFn (factor t)) (slot t i) (factor t (slot t i)) y' *
          slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i)}
  odd_odd : ∀ t i a b, odd t i a b ≠ 0 →
    S'.parity (factor t rslot) a + S'.parity (factor t rslot) b = 1
  odd_algebraic : ∀ t i a b, IsAlgebraic ℚ (odd t i a b)
  odd_unitary : ∀ t i, Unlab (F t) i → queer t i = true →
    slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i) *
      slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i) = 1 ∧
    (slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i))ᴴ =
      slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i)
  odd_anticomm : ∀ t i i', i ≠ i' → Unlab (F t) i → Unlab (F t) i' → queer t i = true →
    queer t i' = true →
    slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i) *
      slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i') =
    -(slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i') *
      slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) (odd t i))
  labelled_slot : ∀ t i, ¬ Unlab (F t) i → ∀ x ∈ ((F t).factor i).carrier,
    ∃ y, cnjBy (W t) x = slotEmbed (List.ofFn (factor t)) rslot (factor t rslot) y

/-- The refinement of a site split: the identification at the factor list `y` is the conjugate of
the entry of `W` at the index tuple with that list, so that vectors go by `W^*` as operators go by
`x ↦ W^* x W`. -/
def SiteSplit.refinement {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {F : ∀ t, SiteFactorization C t} (Z : SiteSplit C F) : Refinement S Z.S' ℂ where
  width := Z.width
  factor := Z.factor
  iso t a y :=
    ∑ b : SpinIdx Z.S' (List.ofFn (Z.factor t)), if idxList b = y then star (Z.W t a b) else 0

/-- **(for Lemma 15.21), the site identifications.** -/
def SiteSplitStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj), (∀ t, GeometricallyUnresolved C t) →
    ∀ F : ∀ t, SiteFactorization C t, Nonempty (SiteSplit C F)

/-- **The refined block spinors before the coordinates** (output of the transport). Over a site
split `Z`, every block spinor is carried to `scalar k` times the Koszul-signed product of the blocks
`blocks k` of a complex spinor list `sp` on the slot alphabet. Every spinor of `sp` is zero on valid
lists, a pair spinor on two unlabelled slots, or a spinor on non-paired slots (labelled slots and
padding) with the modulus property for given projective group bases `G` of the non-paired slot
types. -/
structure SlotData {conj : L.K →+* L.K} {C : ActualCollection L S conj}
    {F : ∀ t, SiteFactorization C t} (spinors : SpinorList L S) (Z : SiteSplit C F) where
  sp : CSpinors Z.S'
  paired : Fin Z.S'.types → Bool
  G : (f : Fin Z.S'.types) → paired f = false → GroupBasis Z.S' f
  coeff_alg : ∀ k, ∀ ℓ ∈ indexLists Z.S' (sp.sites k), IsAlgebraic ℚ (sp.coeff k ℓ)
  coeff_zero : ∀ k ℓ, ℓ ∉ indexLists Z.S' (sp.sites k) → sp.coeff k ℓ = 0
  homogeneous : ∀ k ℓ ℓ', Doubling.ValidLetters (sp.sites k) ℓ →
    Doubling.ValidLetters (sp.sites k) ℓ' → sp.coeff k ℓ ≠ 0 → sp.coeff k ℓ' ≠ 0 →
    (letterParities Z.S' (sp.sites k) ℓ).sum = (letterParities Z.S' (sp.sites k) ℓ').sum
  blocks : Fin spinors.size → List (Block sp.size)
  scalar : Fin spinors.size → ℂ
  scalar_alg : ∀ k, IsAlgebraic ℚ (scalar k)
  cover : ∀ k, CBlocksCover sp (Z.refinement.factorWord (spinors.sites k)) (blocks k)
  law : ∀ k (x : Assignment (Z.refinement.factorWord (spinors.sites k))),
    ∑ ℓ ∈ indexLists S (spinors.sites k),
        L.complexEmbedding (spinors.coeff k ℓ) *
          Z.refinement.transport (spinors.sites k) ℓ (List.ofFn fun i => (x i).val) =
      scalar k * cProductValue sp (blocks k) x
  shape : ∀ k,
    (∀ ℓ ∈ indexLists Z.S' (sp.sites k), sp.coeff k ℓ = 0) ∨
    (∃ f f', sp.sites k = [f, f'] ∧ paired f = true ∧ paired f' = true) ∨
    ∃ hlab : ∀ f ∈ sp.sites k, paired f = false,
      ∀ g : (p : Fin (sp.sites k).length) →
          (G (sp.sites k)[p] (hlab _ (List.getElem_mem p.isLt))).D,
        ModulusZeroOrNorm (fun a : SpinIdx Z.S' (sp.sites k) => sp.coeff k (idxList a))
          (List.ofFn fun p => embedAt (sp.sites k) p
            ((G (sp.sites k)[p] (hlab _ (List.getElem_mem p.isLt))).u (g p))).prod

/-- **(for Lemma 15.21), the transport (T).** -/
def TransportStatement : Prop :=
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} (conj : L.K →+* L.K)
    (C : ActualCollection L S conj) (spinors : SpinorList L S), C.SpinorsActual spinors →
    FullMarginals spinors conj → ∀ (F : ∀ t, SiteFactorization C t) (Z : SiteSplit C F),
    PairClaim C spinors F → LabelledClaim C spinors F → Nonempty (SlotData spinors Z)

/-- **(for Lemma 15.21), the coordinates of the labelled slots (C).** -/
def SlotCoordinateStatement : Prop :=
  CoordinateStatement →
  ∀ {L : ExactFieldPresentation} {S : SiteAlphabet} {conj : L.K →+* L.K}
    {C : ActualCollection L S conj} {F : ∀ t, SiteFactorization C t} (spinors : SpinorList L S)
    (Z : SiteSplit C F), SlotData spinors Z → Nonempty (ComplexTerminal spinors)

/-- **The complex assembly from the three steps.** -/
theorem complexAssembly_of (hW : SiteSplitStatement) (hT : TransportStatement)
    (hC : SlotCoordinateStatement) : ComplexAssemblyStatement := by
  intro hco L S conj C spinors hsp hfull hunres F hpair hlab
  obtain ⟨Z⟩ := hW conj C hunres F
  obtain ⟨D⟩ := hT conj C spinors hsp hfull F Z hpair hlab
  exact hC hco spinors Z D

end Structure

end SymPlGH.Evaluation.Odd.Overlap
