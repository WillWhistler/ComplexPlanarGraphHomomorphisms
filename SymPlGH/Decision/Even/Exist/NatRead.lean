module

public import SymPlGH.Decision.Even.CertRead
public import SymPlGH.Decision.Even.Exist.Native

@[expose] public section

attribute [local simp] Function.swap

/-!
# Native maps of a flat reading with trivial reference

Theorem 42.2 (every transition is native, hence block scalar by simplicity) with
Section 43. In a flat reading whose reference is `ℂ` acting trivially (`TrivFlat`), every
boxed matrix of the right size is the reading of a map (`exists_read_of_boxed`). Given a native class of
flat matrices between words of letters (`NClass`) whose letter sizes are the sizes of the reading, the
maps whose reading is native (`NatR`) are closed under composition, tensor product, adjoint, the
coherence maps and the passages through words without symmetric letters (`natR_comp` ..
`natR_passLetter`). The blocks of the encodings of Lemma 43.2 are then native as soon as the blocks of
the decompositions are (`enc_natR`).
-/

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Even.Exist

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words SymPlGH.Decision.Even.Cert

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C} {r : FlatCat d}

/-- **Every boxed matrix of the right size is a reading** when the reference is `ℂ` acting trivially. -/
theorem exists_read_of_boxed (h : TrivFlat r) {X Y : C} {F : FM} (hb : Boxed (r.osz Y) (r.osz X) F) :
    ∃ f : X ⟶ Y, r.read f = F := by
  have hu : ∀ i < r.dim r.u, i = 0 := by rw [h.du]; intro i hi; omega
  refine r.exists_read F hb ?_ ?_ ?_ ?_
  · show fmul _ _ _ (r.fP (r.ol Y)) F = F
    rw [h.fP]; exact fmul_fid_left hb
  · show fmul _ _ _ F (r.fP (r.ol X)) = F
    rw [h.fP]; exact fmul_fid_right hb
  · intro i hi
    obtain rfl := hu i hi
    show fmul _ _ _ F (r.lact (r.ol X) 0) = fmul _ _ _ (r.lact (r.ol Y) 0) F
    rw [h.lact, h.lact]
    exact (fmul_fid_right hb).trans (fmul_fid_left hb).symm
  · intro i hi
    obtain rfl := hu i hi
    show fmul _ _ _ F (r.ract (r.ol X) 0) = fmul _ _ _ (r.ract (r.ol Y) 0) F
    rw [h.ract, h.ract]
    exact (fmul_fid_right hb).trans (fmul_fid_left hb).symm

variable {sz : ELtr → ℕ} (N : NClass sz)

/-- The letters of an object of a flat reading. -/
def lw (r : FlatCat d) (X : C) : List ELtr := (r.ol X).map ELtr.rem

/-- The letter list of a tensor of objects is the concatenation of the letter lists. -/
theorem lw_tensor (X Y : C) : lw r (X ⊗ Y) = lw r X ++ lw r Y := by
  simp [lw, r.ol_tensor]

/-- The size of the letter word of an object is its size in the reading. -/
theorem eszL_lw (hsz : ∀ c, sz (.rem c) = r.dim c) (X : C) : eszL sz (lw r X) = r.osz X := by
  simp [lw, eszL, FlatCat.osz, szL, Function.comp_def, hsz]

/-- **The native maps of a flat reading**: the maps whose reading belongs to the native class. -/
def NatR (r : FlatCat d) (X Y : C) : Submodule ℂ (X ⟶ Y) := (N.N (lw r X) (lw r Y)).comap r.read

/-- A map is natural exactly when its reading is a native map between the letter lists. -/
theorem mem_natR {X Y : C} {f : X ⟶ Y} : f ∈ NatR N r X Y ↔ r.read f ∈ N.N (lw r X) (lw r Y) := Iff.rfl

variable (h : TrivFlat r) (hsz : ∀ c, sz (.rem c) = r.dim c)
include h hsz

/-- Natural maps are closed under composition. -/
theorem natR_comp {X Y Z : C} {f : X ⟶ Y} {g : Y ⟶ Z} (hf : f ∈ NatR N r X Y) (hg : g ∈ NatR N r Y Z) :
    f ≫ g ∈ NatR N r X Z := by
  rw [mem_natR, read_comp' h]
  have := N.comp hf hg
  rwa [eszL_lw hsz, eszL_lw hsz, eszL_lw hsz] at this

/-- Native maps of a reading are closed under tensor products. -/
theorem natR_tensor {X Y X' Y' : C} {f : X ⟶ Y} {g : X' ⟶ Y'} (hf : f ∈ NatR N r X Y)
    (hg : g ∈ NatR N r X' Y') : (f ⊗ₘ g) ∈ NatR N r (X ⊗ X') (Y ⊗ Y') := by
  rw [mem_natR, read_tensor' h, lw_tensor, lw_tensor]
  have := N.kron hf hg
  rwa [eszL_lw hsz, eszL_lw hsz, eszL_lw hsz, eszL_lw hsz] at this

/-- Natural maps are closed under adjoints. -/
theorem natR_adjoint {X Y : C} {f : X ⟶ Y} (hf : f ∈ NatR N r X Y) : d.adjoint f ∈ NatR N r Y X := by
  rw [mem_natR, r.read_adjoint]
  have := N.adj hf
  rwa [eszL_lw hsz, eszL_lw hsz] at this

/-- Identities are native. -/
theorem natR_id (X : C) : 𝟙 X ∈ NatR N r X X := by
  rw [mem_natR, read_id' h]
  have := N.id (lw r X)
  rwa [eszL_lw hsz] at this

/-- Natural maps are closed under left whiskering. -/
theorem natR_whiskerLeft (Z : C) {X Y : C} {f : X ⟶ Y} (hf : f ∈ NatR N r X Y) :
    Z ◁ f ∈ NatR N r (Z ⊗ X) (Z ⊗ Y) := by
  rw [← MonoidalCategory.id_tensorHom]
  exact natR_tensor N h hsz (natR_id N h hsz Z) hf

/-- Native maps are closed under right whiskering. -/
theorem natR_whiskerRight {X Y : C} {f : X ⟶ Y} (hf : f ∈ NatR N r X Y) (Z : C) :
    f ▷ Z ∈ NatR N r (X ⊗ Z) (Y ⊗ Z) := by
  rw [← MonoidalCategory.tensorHom_id]
  exact natR_tensor N h hsz hf (natR_id N h hsz Z)

/-- Associators are native. -/
theorem natR_assoc_hom (X Y Z : C) : (α_ X Y Z).hom ∈ NatR N r ((X ⊗ Y) ⊗ Z) (X ⊗ (Y ⊗ Z)) := by
  rw [mem_natR, read_assoc_hom h, ← eszL_lw hsz]
  have e : lw r (X ⊗ (Y ⊗ Z)) = lw r ((X ⊗ Y) ⊗ Z) := by simp [lw_tensor]
  rw [e]
  exact N.id _

/-- Inverse associators are native. -/
theorem natR_assoc_inv (X Y Z : C) : (α_ X Y Z).inv ∈ NatR N r (X ⊗ (Y ⊗ Z)) ((X ⊗ Y) ⊗ Z) := by
  rw [mem_natR, read_assoc_inv h, ← eszL_lw hsz]
  have e : lw r ((X ⊗ Y) ⊗ Z) = lw r (X ⊗ (Y ⊗ Z)) := by simp [lw_tensor]
  rw [e]
  exact N.id _

omit h hsz in
/-- With trivial reference the letter word of the unit is the reference code. -/
theorem lw_unit (hu : r.u = 0) : lw r (𝟙_ C) = [.rem 0] := by
  simp [lw, r.ol_unit, hu]

/-- With trivial reference right unitors are native. -/
theorem natR_ru_hom (hu : r.u = 0) (X : C) : (ρ_ X).hom ∈ NatR N r (X ⊗ 𝟙_ C) X := by
  rw [mem_natR, read_rightUnitor_hom h, ← eszL_lw hsz, lw_tensor, lw_unit hu]
  exact N.id_append_unit_left _

variable {κ Λ : Type} [IsEmpty Λ] {R : κ → C} {D : Λ → C}

omit h hsz in
/-- A word without symmetric letters reads as units. -/
theorem lw_real (hu : r.u = 0) : ∀ U : Word Λ, ∃ n, lw r (real D U) = List.replicate n (.rem 0)
  | .empty => ⟨1, lw_unit hu⟩
  | .letter a => (IsEmpty.false a).elim
  | .tensor U V => by
    obtain ⟨n, hn⟩ := lw_real hu U
    obtain ⟨m, hm⟩ := lw_real hu V
    exact ⟨n + m, by rw [real_tensor, lw_tensor, hn, hm, List.replicate_add]⟩

/-- With trivial reference every letter passage is native. -/
theorem natR_passLetter (hu : r.u = 0) (P : LetterPassages κ Λ R D) (U : Word Λ) (L : Λ ⊕ κ) :
    P.passLetter U L ∈ NatR N r (real D U ⊗ gl R D L) (gl R D L ⊗ real D U) := by
  rw [mem_natR, read_passLetter h P U L, ← eszL_lw hsz, lw_tensor, lw_tensor]
  obtain ⟨n, hn⟩ := lw_real (D := D) hu U
  rw [hn, N.mem_replicate_left_iff, N.mem_append_replicate_right_iff]
  exact N.id _

/-- **The blocks of the encodings are native** when the blocks of the decompositions are (Lemma 43.2,
the transitions `T_{iU,L}` are composites of coherence maps, passages and blocks of `e`). -/
theorem enc_natR (hu : r.u = 0) (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D)
    (hE : ∀ i l, ∀ x ∈ E.blocks i l, x.2.2 ∈ NatR N r _ _) :
    ∀ (Y : Word (Λ ⊕ κ)) (i : Option κ) (U : Word Λ), ∀ q ∈ enc P E Y i U, q.2.2 ∈ NatR N r _ _
  | .empty, i, U, q, hq => by
    simp only [enc, List.mem_singleton] at hq
    subst hq
    exact natR_ru_hom N h hsz hu _
  | .letter (.inl a), _, _, _, _ => (IsEmpty.false a).elim
  | .letter (.inr l), i, U, q, hq => by
    simp only [enc, List.mem_map] at hq
    obtain ⟨x, hx, rfl⟩ := hq
    refine natR_comp N h hsz (natR_assoc_hom N h hsz _ _ _) (natR_comp N h hsz
      (natR_whiskerLeft N h hsz _ (natR_passLetter N h hsz hu P U _)) (natR_comp N h hsz
        (natR_assoc_inv N h hsz _ _ _) (natR_comp N h hsz (natR_whiskerRight N h hsz (hE i l x hx) _)
          (natR_assoc_hom N h hsz _ _ _))))
  | .tensor Y₁ Y₂, i, U, q, hq => by
    simp only [enc, List.mem_flatMap, List.mem_map] at hq
    obtain ⟨p, hp, q', hq', rfl⟩ := hq
    exact natR_comp N h hsz (natR_assoc_inv N h hsz _ _ _) (natR_comp N h hsz
      (natR_whiskerRight N h hsz (enc_natR hu P E hE Y₁ i U p hp) _) (enc_natR hu P E hE Y₂ p.1 p.2.1 q' hq'))

end SymPlGH.Decision.Even.Exist
