module

public import SymPlGH.Evaluation.Odd.Overlap.Programs.Twist
public import SymPlGH.Evaluation.Odd.Overlap.Programs.CompressedSpinors

/-!
# Twisting commutes with compressing

See Section 15.

The compression of a twisted spinor along corners `g` is the twist of the compressed spinor at the
same slots (`coeff_compress_twist`): the corner bases are homogeneous (`CornerLaws.homog`), so at
every nonzero term of the compression the parity of a letter equals the parity of its corner letter.
The statements are read through functions on `ℕ` (`CompatN`, `chiN`, `twN`) so that they do not depend
on the index types of the slots.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace Compress

open Corner Factor Twist
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators

variable {L : ExactFieldPresentation} {S S' : SiteAlphabet} (D : CornerData L S S') (conj : L.K →+* L.K)

/-- Corners over a word of sites. -/
def CompatN (ts : List (Fin S.types)) (g : ℕ → Fin S'.types) : Prop :=
  ∀ i (h : i < ts.length), D.base (g i) = ts[i]

/-- The compression of a coordinate function along corners `g`. -/
def chiN (ts : List (Fin S.types)) (g : ℕ → Fin S'.types) (ψ : List ℕ → L.K) (ℓ' : List ℕ) : L.K :=
  ∑ ℓ ∈ validLists ts, (∏ i ∈ Finset.range ts.length, conj (Vn D (g i) (ℓ.getD i 0) (ℓ'.getD i 0))) * ψ ℓ

/-- The twist exponent on the corner letters. -/
def twN (g : ℕ → Fin S'.types) (len : ℕ) (h : ℕ → Bool) (ℓ' : List ℕ) : ZMod 2 :=
  ∑ i ∈ Finset.range len, if h i then S'.parity (g i) (ℓ'.getD i 0) else 0

/-- Compatibility of a relabelling with a spinor is compatibility with its site word. -/
theorem compat_iff (spinors : SpinorList L S) (k : Fin spinors.size) (g : ℕ → Fin S'.types) :
    Compat D spinors k (fun i => g i) ↔ CompatN D (spinors.sites k) g :=
  ⟨fun h i hi => h ⟨i, hi⟩, fun h i => h i.val i.isLt⟩

/-- The coefficient `chi` of a spinor is the word-level coefficient `chiN` of its sites and
    coefficients. -/
theorem chi_eq_chiN (spinors : SpinorList L S) (k : Fin spinors.size) (g : ℕ → Fin S'.types) (ℓ' : List ℕ) :
    chi D conj spinors k (fun i => g i) ℓ' = chiN D conj (spinors.sites k) g (spinors.coeff k) ℓ' := by
  unfold chi chiN
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Fin.prod_univ_eq_prod_range (fun i => conj (Vn D (g i) (ℓ.getD i 0) (ℓ'.getD i 0)))]

open Classical in
/-- The coefficients of the compressed spinors are the twisted coefficients on compatible corners
    and zero elsewhere. -/
theorem coeff_cEnum (spinors : SpinorList L S) (k : Fin spinors.size) (g : ℕ → Fin S'.types) (ℓ' : List ℕ) :
    (compressedSpinors D conj spinors).coeff (cEnum spinors ⟨k, fun i => g i⟩) ℓ' =
      if CompatN D (spinors.sites k) g then chiN D conj (spinors.sites k) g (spinors.coeff k) ℓ' else 0 := by
  unfold compressedSpinors
  dsimp only
  rw [Equiv.symm_apply_apply]
  by_cases hc : CompatN D (spinors.sites k) g
  · rw [ite_eq_left ((compat_iff D spinors k g).mpr hc), ite_eq_left hc, chi_eq_chiN]
  · rw [ite_eq_right (fun h => hc ((compat_iff D spinors k g).mp h)), ite_eq_right hc]

/-- The sites of a compressed spinor are its chosen corner sites. -/
theorem sites_cEnum (spinors : SpinorList L S) (k : Fin spinors.size) (ζ : Fin (spinors.sites k).length → Fin S'.types) :
    (compressedSpinors D conj spinors).sites (cEnum spinors ⟨k, ζ⟩) = List.ofFn ζ := by
  unfold compressedSpinors
  dsimp only
  rw [Equiv.symm_apply_apply]

variable {D conj}

/-- **The twist passes through the compression** at the nonzero terms. -/
theorem chiN_twist (laws : CornerLaws D conj) (ts : List (Fin S.types)) (g : ℕ → Fin S'.types)
    (hc : CompatN D ts g) (h : ℕ → Bool) (ψ : List ℕ → L.K) (ℓ' : List ℕ) :
    chiN D conj ts g (fun ℓ => signOf L (twistExp ts (fun i => h i) ℓ) * ψ ℓ) ℓ' =
      signOf L (twN g ts.length h ℓ') * chiN D conj ts g ψ ℓ' := by
  unfold chiN
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  by_cases hz : ∏ i ∈ Finset.range ts.length, conj (Vn D (g i) (ℓ.getD i 0) (ℓ'.getD i 0)) = 0
  · rw [hz]; ring
  · have key : twistExp ts (fun i => h i) ℓ = twN g ts.length h ℓ' := by
      rw [twistExp_eq_sum, twN, ← Fin.sum_univ_eq_sum_range (fun i => if h i then S'.parity (g i) (ℓ'.getD i 0) else 0)]
      refine Finset.sum_congr rfl fun i _ => ?_
      by_cases hi : h i
      · simp only [hi, ↓reduceIte]
        have hf := Finset.prod_ne_zero_iff.mp hz i (Finset.mem_range.mpr i.isLt)
        have hV : Vn D (g i) (ℓ.getD i 0) (ℓ'.getD i 0) ≠ 0 := fun h0 => hf (by rw [h0, map_zero])
        unfold Vn at hV
        split_ifs at hV with hin
        · have := laws.homog (g i) _ _ hV
          have e : (ts[i] : Fin S.types) = D.base (g i) := (hc i i.isLt).symm
          rw [e]
          exact this
        · exact absurd rfl hV
      · simp [hi]
    dsimp only
    rw [key]
    ring

end Compress

end SymPlGH.Evaluation.Odd.Overlap
