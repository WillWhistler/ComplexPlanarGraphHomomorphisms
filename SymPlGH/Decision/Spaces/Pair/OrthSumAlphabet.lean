module

public import SymPlGH.Decision.Spaces.Pair.SymAlphabet

/-!
# Orthogonal sums of alphabets with no products between distinct summands

See Section 44 and Lemma 43.6: the letters `T, L, D` of the pair criterion are reassembled over the
components, with `D, D̄` carrying positive symmetric cups chosen componentwise, and the graded test runs over the
resulting sum of corners; in the absence of such letters the checks separate by group.

In a monoidal dagger category, let letters `D a` and remainders `R i` be orthogonal sums of letters `D_j a` and
remainders `R_j i` of finitely many alphabets `j`, with no products between two distinct alphabets: `1 (X_j ⊗ Y_k) = 0`
for `j ≠ k`. Then:

* half-braidings of the summand letters, symmetric within each alphabet, sum to central letters
  (`sumCentralLetters`): across two alphabets the double crossing is an endomorphism of a zero object;
* exchanged conjugate cups of the summand letters sum to exchanged cups of the sum (`directSum_exchanged`, with the
  snakes of `ConjugatePair.cups`), and the words of the letters pair with their duals (`wordPairs`);
* isometric decompositions of the products of two remainders of each alphabet into normal words, embedded side by
  side, form an isometric decomposition of the products of two remainders of the sum (`Decompositions.orthSum`,
  `Decompositions.orthSum_isometric`): the blocks of an alphabet `j` start with the projections onto the summands `j`
  and end with the inclusions of the summands `j` of the remainder and the letters, and the products of the projections
  onto two distinct summands vanish.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Spaces.Pair

open CategoryTheory MonoidalCategory
open SymPlGH.CompactOpening SymPlGH.Tensor.Symmetry SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Spaces.Sharp
open SymPlGH.Decision.Spaces.Fibres

universe u v

variable {K : Type u} [Category.{v} K] [MonoidalCategory K] [Preadditive K] [Linear ℂ K]
  [MonoidalPreadditive K] [MonoidalLinear ℂ K] {dK : MonoidalDagger K}

/-- An arrow out of an object whose identity vanishes vanishes. -/
theorem eq_zero_of_id_eq_zero_left {X Y : K} (h : 𝟙 X = 0) (f : X ⟶ Y) : f = 0 := by
  rw [← Category.id_comp f, h, Limits.zero_comp]

/-! ### Central letters of an orthogonal sum -/

section Letters

variable {Λ : Type} {n : ℕ} (D : Λ → K) (Dj : Fin n → Λ → K) (O : ∀ a, OrthDecomp dK (D a) n (fun j => Dj j a))
  (H : ∀ j a, HalfBraiding dK (Dj j a))

/-- **The central letters of an orthogonal sum of letters** (Section 44): the
half-braidings of the summands summed (`HalfBraiding.ofDecomp`); symmetric on letters since they are within each
alphabet and products of letters of two distinct alphabets vanish. -/
def sumCentralLetters (hsymm : ∀ j a b, (H j a).hb (Dj j b) ≫ (H j b).hb (Dj j a) = 𝟙 _)
    (hzero : ∀ j k, j ≠ k → ∀ a b, 𝟙 (Dj j a ⊗ Dj k b) = 0) : CentralLetters D dK where
  hb a := (HalfBraiding.ofDecomp (O a) fun j => H j a).hb
  natural a _ _ f := (HalfBraiding.ofDecomp (O a) fun j => H j a).natural f
  tensor a := (HalfBraiding.ofDecomp (O a) fun j => H j a).tensor
  unit a := (HalfBraiding.ofDecomp (O a) fun j => H j a).unit
  unitary a := (HalfBraiding.ofDecomp (O a) fun j => H j a).unitary
  unitary' a := (HalfBraiding.ofDecomp (O a) fun j => H j a).unitary'
  symm a b := ofDecomp_symm_left (O a) (fun j => H j a) (HalfBraiding.ofDecomp (O b) fun j => H j b) fun j =>
    ofDecomp_symm_right (O b) (fun k => H k b) (H j a) fun k => by
      by_cases hjk : j = k
      · subst hjk; exact hsymm j a b
      · have hz := hzero j k hjk a b
        rw [hz]
        exact eq_zero_of_id_eq_zero_left hz _

end Letters

/-! ### Exchanged cups of an orthogonal sum -/

section Cups

/-- **The snakes of a conjugate pair**, in the form of `ConjugateCups`. -/
theorem ConjugatePair.cups {X : K} (P : ConjugatePair dK X) :
    (λ_ X).inv ≫ (P.s ▷ X) ≫ (α_ _ _ _).hom ≫ (X ◁ dK.adjoint P.r) ≫ (ρ_ X).hom = 𝟙 X ∧
      (λ_ P.dual).inv ≫ (P.r ▷ P.dual) ≫ (α_ _ _ _).hom ≫ (P.dual ◁ dK.adjoint P.s) ≫ (ρ_ P.dual).hom =
        𝟙 P.dual := by
  refine ⟨?_, ?_⟩
  · have z := P.zag
    rw [reassoc_of% z]; exact (Iso.inv_hom_id_assoc _ _).trans (Iso.inv_hom_id _)
  · have z : P.r ▷ P.dual ≫ (α_ _ _ _).hom ≫ P.dual ◁ dK.adjoint P.s = (λ_ P.dual).hom ≫ (ρ_ P.dual).inv :=
      P.dualPair.zag
    rw [reassoc_of% z]; exact (Iso.inv_hom_id_assoc _ _).trans (Iso.inv_hom_id _)

variable {n : ℕ} {X Xb : K} {A : Fin n → K} (P : ∀ j, ConjugatePair dK (A j)) (Ot : OrthDecomp dK X n A)
  (Of : OrthDecomp dK Xb n (fun j => (P j).dual)) (H : ∀ j, HalfBraiding dK (A j))

/-- **The direct sum of exchanged cups is exchanged** by the summed half-braiding (Section 44). -/
theorem directSum_exchanged (hex : ∀ j, (P j).s ≫ (H j).hb (P j).dual = (P j).r) :
    (ConjugatePair.directSum P Ot Of).s ≫ (HalfBraiding.ofDecomp Ot H).hb Xb =
      (ConjugatePair.directSum P Ot Of).r := by
  change ConjugatePair.sumS P Ot Of ≫ decompHb Ot H Xb = ConjugatePair.sumR P Ot Of
  simp only [ConjugatePair.sumS, ConjugatePair.sumR, decompHb, Preadditive.sum_comp, Preadditive.comp_sum,
    Category.assoc]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [Finset.sum_eq_single j]
  · have e : (Ot.ι j ⊗ₘ Of.ι j) ≫ dK.adjoint (Ot.ι j) ▷ Xb = A j ◁ Of.ι j := by
      rw [← tensorHom_id, tensorHom_comp_tensorHom, Ot.iso j, Category.comp_id, id_tensorHom]
    calc (P j).s ≫ (Ot.ι j ⊗ₘ Of.ι j) ≫ dK.adjoint (Ot.ι j) ▷ Xb ≫ (H j).hb Xb ≫ Xb ◁ Ot.ι j
        = (P j).s ≫ (A j ◁ Of.ι j ≫ (H j).hb Xb) ≫ Xb ◁ Ot.ι j := by
          rw [reassoc_of% e]; simp only [Category.assoc]
      _ = (P j).s ≫ ((H j).hb (P j).dual ≫ Of.ι j ▷ A j) ≫ Xb ◁ Ot.ι j := by rw [(H j).natural]
      _ = ((P j).s ≫ (H j).hb (P j).dual) ≫ Of.ι j ▷ A j ≫ Xb ◁ Ot.ι j := by simp only [Category.assoc]
      _ = (P j).r ≫ (Of.ι j ⊗ₘ Ot.ι j) := by rw [hex j, MonoidalCategory.tensorHom_def]
  · intro k _ hk
    rw [← Category.assoc (Ot.ι k ⊗ₘ Of.ι k), ← tensorHom_id, tensorHom_comp_tensorHom, Ot.orth k j hk,
      MonoidalPreadditive.zero_tensor, Limits.zero_comp, Limits.comp_zero]
  · intro hj; exact absurd (Finset.mem_univ j) hj

end Cups

/-! ### Pairings of the words -/

section Words

variable (D : Bool → K) (e₁ : ExactPairing (D false) (D true)) (e₂ : ExactPairing (D true) (D false))

/-- **The exact pairings of the words in `D`** with their duals, nested from the pairings of the two letters. -/
@[instance_reducible]
def wordPairs : (V : Word Bool) → ExactPairing (real D (dualD V)) (real D V)
  | .empty => exactPairingUnit
  | .letter true => e₁
  | .letter false => e₂
  | .tensor X Y =>
    letI := wordPairs X
    letI := wordPairs Y
    ExactPairing.tensor (X₁ := real D (dualD Y)) (X₂ := real D (dualD X)) (Y₁ := real D Y) (Y₂ := real D X)

end Words

/-! ### Decompositions of an orthogonal sum of remainders -/

section Decomp

variable {κ Λ : Type} {n : ℕ} {R : κ → K} {D : Λ → K} {Rj : Fin n → κ → K} {Dj : Fin n → Λ → K}
  (OR : ∀ i, OrthDecomp dK (R i) n (fun j => Rj j i)) (OD : ∀ a, OrthDecomp dK (D a) n (fun j => Dj j a))

/-- The projection of a remainder of the sum onto its summand `j` (the identity of the unit at `none`). -/
def sumRemπ (j : Fin n) : ∀ i : Option κ, rem R i ⟶ rem (Rj j) i
  | none => 𝟙 _
  | some i => dK.adjoint ((OR i).ι j)

/-- The inclusion of the summand `j` of a remainder of the sum (the identity of the unit at `none`). -/
def sumRemι (j : Fin n) : ∀ i : Option κ, rem (Rj j) i ⟶ rem R i
  | none => 𝟙 _
  | some i => (OR i).ι j

/-- The inclusion of a word of the summand letters `j` into the word of the letters of the sum. -/
def sumRealι (j : Fin n) : ∀ V : Word Λ, real (Dj j) V ⟶ real D V
  | .empty => 𝟙 _
  | .letter a => (OD a).ι j
  | .tensor U V => sumRealι j U ⊗ₘ sumRealι j V

/-- The summand inclusion of a remainder position is an isometry. -/
theorem sumRemι_iso (j : Fin n) : ∀ i : Option κ, sumRemι OR j i ≫ dK.adjoint (sumRemι OR j i) = 𝟙 _
  | none => by change 𝟙 _ ≫ dK.adjoint (𝟙 _) = 𝟙 _; rw [dK.adjoint_id, Category.comp_id]
  | some i => (OR i).iso j

/-- The summand inclusion of a realized word is an isometry. -/
theorem sumRealι_iso (j : Fin n) : ∀ V : Word Λ, sumRealι OD j V ≫ dK.adjoint (sumRealι OD j V) = 𝟙 _
  | .empty => by change 𝟙 _ ≫ dK.adjoint (𝟙 _) = 𝟙 _; rw [dK.adjoint_id, Category.comp_id]
  | .letter a => (OD a).iso j
  | .tensor U V => by
    change (sumRealι OD j U ⊗ₘ sumRealι OD j V) ≫ dK.adjoint (sumRealι OD j U ⊗ₘ sumRealι OD j V) = 𝟙 _
    rw [adjoint_tensorHom', tensorHom_comp_tensorHom, sumRealι_iso j U, sumRealι_iso j V, id_tensorHom_id]

/-- The adjoint of the summand projection of a remainder position is its inclusion. -/
theorem sumRemπ_adjoint (j : Fin n) : ∀ i : Option κ, dK.adjoint (sumRemπ OR j i) = sumRemι OR j i
  | none => dK.adjoint_id _
  | some _ => dK.adjoint_adjoint _

/-- **A block of the summand alphabet `j`, embedded in the sum.** -/
def sumBlock (j : Fin n) (i : Option κ) (l : κ) (x : Block (Rj j) (Dj j) (rem (Rj j) i ⊗ gl (Rj j) (Dj j) (.inr l))) :
    Block R D (rem R i ⊗ gl R D (.inr l)) :=
  ⟨x.1, x.2.1, (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ x.2.2 ≫ (sumRemι OR j x.1 ⊗ₘ sumRealι OD j x.2.1)⟩

/-- **The decompositions of the products of two remainders of the sum**: the blocks of the summand alphabets, embedded
side by side. -/
def Decompositions.orthSum (E : ∀ j, Decompositions κ Λ (Rj j) (Dj j)) : Decompositions κ Λ R D where
  blocks i l := (List.finRange n).flatMap fun j => ((E j).blocks i l).map (sumBlock OR OD j i l)

/-- The Gram map of a summand block is the conjugated Gram map of the block. -/
theorem sumBlock_iso (j : Fin n) (i : Option κ) (l : κ)
    (x : Block (Rj j) (Dj j) (rem (Rj j) i ⊗ gl (Rj j) (Dj j) (.inr l))) :
    (sumBlock OR OD j i l x).2.2 ≫ dK.adjoint (sumBlock OR OD j i l x).2.2 =
      (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (x.2.2 ≫ dK.adjoint x.2.2) ≫
        (sumRemι OR j i ⊗ₘ (OR l).ι j) := by
  change ((sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ x.2.2 ≫ (sumRemι OR j x.1 ⊗ₘ sumRealι OD j x.2.1)) ≫
    dK.adjoint ((sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ x.2.2 ≫
      (sumRemι OR j x.1 ⊗ₘ sumRealι OD j x.2.1)) = _
  rw [dK.adjoint_comp, dK.adjoint_comp, adjoint_tensorHom', adjoint_tensorHom', sumRemπ_adjoint,
    dK.adjoint_adjoint]
  simp only [Category.assoc]
  rw [← Category.assoc (sumRemι OR j x.1 ⊗ₘ sumRealι OD j x.2.1), tensorHom_comp_tensorHom, sumRemι_iso,
    sumRealι_iso, id_tensorHom_id, Category.id_comp]

/-- **The decompositions of the sum are isometric** when those of the summands are and products of remainders of two
distinct summands vanish. -/
theorem Decompositions.orthSum_isometric {E : ∀ j, Decompositions κ Λ (Rj j) (Dj j)}
    (hE : ∀ j, (E j).Isometric dK) (hzero : ∀ j k, j ≠ k → ∀ i l, 𝟙 (Rj j i ⊗ Rj k l) = 0) :
    (Decompositions.orthSum OR OD E).Isometric dK := by
  intro i l
  unfold IsIsometryList
  change (((List.finRange n).flatMap fun j => ((E j).blocks i l).map (sumBlock OR OD j i l)).map
    fun p => p.2.2 ≫ dK.adjoint p.2.2).sum = 𝟙 _
  rw [list_sum_flatMap]
  have hj : ∀ j, ((((E j).blocks i l).map (sumBlock OR OD j i l)).map fun p => p.2.2 ≫ dK.adjoint p.2.2).sum =
      (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (sumRemι OR j i ⊗ₘ (OR l).ι j) := by
    intro j
    rw [List.map_map]
    have e : ∀ x ∈ (E j).blocks i l, ((fun p : Block R D (rem R i ⊗ gl R D (.inr l)) =>
        p.2.2 ≫ dK.adjoint p.2.2) ∘ sumBlock OR OD j i l) x =
        (sumRemπ OR j i ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (x.2.2 ≫ dK.adjoint x.2.2) ≫
          (sumRemι OR j i ⊗ₘ (OR l).ι j) := fun x _ => sumBlock_iso OR OD j i l x
    rw [List.map_congr_left e, list_sum_conj]
    have h1 := hE j i l
    unfold IsIsometryList at h1
    rw [h1, Category.id_comp]
  simp only [hj]
  rw [← Fin.sum_univ_def]
  rcases i with _ | i
  · change ∑ j, (𝟙 _ ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ (𝟙 _ ⊗ₘ (OR l).ι j) = 𝟙 _
    simp only [tensorHom_comp_tensorHom, Category.id_comp]
    rw [← tensor_sum, (OR l).total, id_tensorHom_id]
  · change ∑ j, (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ ((OR i).ι j ⊗ₘ (OR l).ι j) = 𝟙 _
    have hcross : ∀ j k, j ≠ k → (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι k)) ≫
        ((OR i).ι j ⊗ₘ (OR l).ι k) = 0 := by
      intro j k hjk
      rw [eq_zero_of_id_eq_zero_left (hzero j k hjk i l) ((OR i).ι j ⊗ₘ (OR l).ι k), Limits.comp_zero]
    have hsum : (∑ j, (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι j)) ≫ ((OR i).ι j ⊗ₘ (OR l).ι j)) =
        ∑ j, ∑ k, (dK.adjoint ((OR i).ι j) ⊗ₘ dK.adjoint ((OR l).ι k)) ≫ ((OR i).ι j ⊗ₘ (OR l).ι k) := by
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [Finset.sum_eq_single j]
      · intro k _ hk; exact hcross j k (Ne.symm hk)
      · intro hj; exact absurd (Finset.mem_univ j) hj
    have hid : 𝟙 (R i ⊗ R l) = (∑ j, dK.adjoint ((OR i).ι j) ≫ (OR i).ι j) ⊗ₘ
        (∑ k, dK.adjoint ((OR l).ι k) ≫ (OR l).ι k) := by
      rw [(OR i).total, (OR l).total, id_tensorHom_id]
    rw [hsum, hid, sum_tensor]
    simp only [tensor_sum, tensorHom_comp_tensorHom]

/-- If each component decomposition has at most `B` blocks, the orthogonal sum has at most `n * B`
    blocks. -/
theorem Decompositions.orthSum_length (E : ∀ j, Decompositions κ Λ (Rj j) (Dj j)) (i : Option κ) (l : κ) {B : ℕ}
    (hB : ∀ j, ((E j).blocks i l).length ≤ B) : ((Decompositions.orthSum OR OD E).blocks i l).length ≤ n * B := by
  change ((List.finRange n).flatMap fun j => ((E j).blocks i l).map (sumBlock OR OD j i l)).length ≤ n * B
  rw [List.length_flatMap]
  refine (List.sum_le_length_nsmul _ B fun m hm => ?_).trans ?_
  · obtain ⟨j, _, rfl⟩ := List.mem_map.1 hm
    rw [List.length_map]; exact hB j
  · simp

/-- Every block of an orthogonal sum of decompositions comes from a block of a component. -/
theorem Decompositions.mem_orthSum {E : ∀ j, Decompositions κ Λ (Rj j) (Dj j)} {i : Option κ} {l : κ}
    {x : Block R D (rem R i ⊗ gl R D (.inr l))} (hx : x ∈ (Decompositions.orthSum OR OD E).blocks i l) :
    ∃ j, ∃ y ∈ (E j).blocks i l, x.2.1 = y.2.1 := by
  obtain ⟨j, -, hj⟩ := List.mem_flatMap.1 hx
  obtain ⟨y, hy, rfl⟩ := List.mem_map.1 hj
  exact ⟨j, y, hy, rfl⟩

end Decomp

end SymPlGH.Decision.Spaces.Pair
