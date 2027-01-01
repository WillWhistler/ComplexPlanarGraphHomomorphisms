module

public import SymPlGH.Decision.Even.CertRead

/-!
# Readings of the encodings of letters and of pairs of names

Lemma 43.2 (the encodings `E_X` of general words by successive transitions
`T_{iU,L} = (e_{i,L} 1_U)(1_i c_{U,L})`) with Section 42 (unitary decompositions of every
old letter `X` and every pair of names are used). With a trivial reference and no symmetric letters the
encodings of a letter are the blocks of `e_{0,l}` (`read_encodings_letter`), and the encodings of a
word `R_i R_j` of two names are the blocks of `e_{0,i}` followed by the blocks of `e_{k,j}`, read as
`y (x ⊗ 1)` (`read_encodings_pair`): every coherence map in between reads as an identity.
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false
set_option linter.unusedSimpArgs false

namespace SymPlGH.Decision.Even.Cert

open CategoryTheory MonoidalCategory SymPlGH.Decision.Compile SymPlGH.Decision.Compile.Bal
open SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words

variable {C : Type*} [Category C] [MonoidalCategory C] [Preadditive C] [Linear ℂ C]
  [MonoidalPreadditive C] [MonoidalLinear ℂ C] {d : MonoidalDagger C}
variable {r : FlatCat d} (h : TrivFlat r)
variable {κ Λ : Type} [IsEmpty Λ] {R : κ → C} {D : Λ → C} (P : LetterPassages κ Λ R D)
  (E : Decompositions κ Λ R D)
include h

/-- The reading of the start map of a word is its listed form. -/
theorem read_start (X : Word (Λ ⊕ κ)) :
    r.read (start (R := R) (D := D) X) = fid (r.osz (real (gl R D) X)) := by
  simp only [start, read_comp' h, read_whiskerRight' h, read_leftUnitor_inv h, read_rightUnitor_inv h,
    osz_unit' h, osz_tensor' h, fkron_fid, one_mul, mul_one]
  exact fmul_fid_left (boxed_fid _)

/-- The reading of the block of a letter read after a normal word. -/
theorem read_enc_letter (i : Option κ) (U : Word Λ) (l : κ) (x : Block R D (rem R i ⊗ gl R D (.inr l))) :
    r.read ((α_ _ _ _).hom ≫ rem R i ◁ P.passLetter U (.inr l) ≫ (α_ _ _ _).inv ≫
      x.2.2 ▷ real D U ≫ (α_ _ _ _).hom) = r.read x.2.2 := by
  have hU := osz_real h (D := D) U
  have hb := read_boxed h x.2.2
  rw [read_comp_fid_right h _ _ (read_assoc_hom h _ _ _) (by simp only [osz_tensor' h]; ring)]
  rw [read_comp_fid_right h _ _ (by rw [read_whiskerLeft' h, read_passLetter h]; simp only [osz_tensor' h, hU, mul_one, one_mul, fkron_fid])
    (by simp only [osz_tensor' h, hU]; ring)]
  rw [read_comp_fid_right h _ _ (read_assoc_inv h _ _ _) (by simp only [osz_tensor' h]; ring)]
  rw [read_comp_fid_left h _ _ (read_assoc_hom h _ _ _) (by simp only [osz_tensor' h]; ring)]
  rw [read_whiskerRight' h, hU, fkron_one_right hb]

/-- The size of a name. -/
abbrev dsz (r : FlatCat d) (R : κ → C) (k : Option κ) : ℕ := r.osz (rem R k)

/-- The size of the normal word at `k` and `V` is the size `dsz r R k`. -/
theorem osz_normal' (k : Option κ) (V : Word Λ) : r.osz (normal R D k V) = dsz r R k := by
  rw [normal, osz_tensor' h, osz_real h, mul_one]

/-- The reading of a block map is boxed to the sizes of its ends. -/
theorem read_boxed_block {A : C} (x : Block R D A) : Boxed (dsz r R x.1) (r.osz A) (r.read x.2.2) :=
  (read_boxed h x.2.2).mono (osz_normal' h x.1 x.2.1) rfl

/-- **The encodings of a letter are the blocks of `e_{0,l}`.** -/
theorem read_encodings_letter (l : κ) :
    (encodings P E (.letter (.inr l))).map (fun b => (b.1, r.read b.2.2)) =
      (E.blocks none l).map (fun x => (x.1, r.read x.2.2)) := by
  simp only [encodings, enc, List.map_map, Function.comp_def]
  refine List.map_congr_left fun x _ => ?_
  congr 1
  rw [read_comp_fid_right h _ _ (read_start h _) (by simp only [osz_tensor' h, osz_unit' h]; ring),
    read_enc_letter h P none .empty l x]

/-- The reading of an encoding block of a product word. -/
theorem read_block_tensor {X₁ X₂ : Word (Λ ⊕ κ)} (p : Block R D (normal R D none .empty ⊗ real (gl R D) X₁))
    (q : Block R D (normal R D p.1 p.2.1 ⊗ real (gl R D) X₂)) :
    r.read (start (.tensor X₁ X₂) ≫ (α_ _ _ _).inv ≫ p.2.2 ▷ _ ≫ q.2.2) =
      fmul (r.osz (normal R D q.1 q.2.1)) (r.osz (normal R D p.1 p.2.1 ⊗ real (gl R D) X₂))
        (r.osz ((normal R D none .empty ⊗ real (gl R D) X₁) ⊗ real (gl R D) X₂)) (r.read q.2.2)
        (fkron (r.osz (normal R D p.1 p.2.1)) (r.osz (normal R D none .empty ⊗ real (gl R D) X₁))
          (r.osz (real (gl R D) X₂)) (r.osz (real (gl R D) X₂)) (r.read p.2.2) (fid (r.osz (real (gl R D) X₂)))) := by
  rw [read_comp_fid_right h _ _ (read_start h _) (by simp only [osz_tensor' h, osz_unit' h, real_tensor]; ring),
    read_comp_fid_right h _ _ (read_assoc_inv h _ _ _) (by simp only [osz_tensor' h]; ring),
    read_comp' h, read_whiskerRight' h]

/-- The readings of the transitions reading a word from a normal word. -/
def encRd (r : FlatCat d) (P : LetterPassages κ Λ R D) (E : Decompositions κ Λ R D) (Y : Word (Λ ⊕ κ))
    (i : Option κ) (U : Word Λ) : List (Option κ × Word Λ × FM) :=
  (enc P E Y i U).map fun q => (q.1, q.2.1, r.read q.2.2)

/-- The encoding reading of the empty word is the identity block. -/
theorem encRd_empty (i : Option κ) (U : Word Λ) :
    encRd r P E .empty i U = [(i, U, fid (dsz r R i))] := by
  simp only [encRd, enc, List.map_cons, List.map_nil, read_rightUnitor_hom h, osz_normal' h]

/-- The encoding reading of a remainder letter is the list of its blocks. -/
theorem encRd_letter (i : Option κ) (U : Word Λ) (l : κ) :
    encRd r P E (.letter (.inr l)) i U = (E.blocks i l).map fun x => (x.1, .tensor x.2.1 U, r.read x.2.2) := by
  simp only [encRd, enc, List.map_map, Function.comp_def]
  refine List.map_congr_left fun x _ => ?_
  rw [read_enc_letter h P i U l x]

/-- The size of a general word. -/
abbrev wsz (r : FlatCat d) (R : κ → C) (D : Λ → C) (X : Word (Λ ⊕ κ)) : ℕ := r.osz (real (gl R D) X)

/-- **The encodings of a product word, read.** -/
theorem read_encodings_tensor (X₁ X₂ : Word (Λ ⊕ κ)) :
    (encodings P E (.tensor X₁ X₂)).map (fun b => (b.1, r.read b.2.2)) =
      (encRd r P E X₁ none .empty).flatMap fun p => (encRd r P E X₂ p.1 p.2.1).map fun q =>
        (q.1, fmul (dsz r R q.1) (dsz r R p.1 * wsz r R D X₂) (wsz r R D X₁ * wsz r R D X₂) q.2.2
          (fkron (dsz r R p.1) (wsz r R D X₁) (wsz r R D X₂) (wsz r R D X₂) p.2.2 (fid (wsz r R D X₂)))) := by
  simp only [encodings, enc, encRd, List.map_map, List.map_flatMap, List.flatMap_map, Function.comp_def]
  refine List.flatMap_congr fun p _ => List.map_congr_left fun q _ => ?_
  congr 1
  have e1 : r.osz (normal R D none Word.empty ⊗ real (gl R D) X₁) = wsz r R D X₁ := by
    rw [osz_tensor' h, osz_normal' h, dsz, rem, osz_unit' h, one_mul]
  rw [read_block_tensor h p q, osz_normal' h, osz_tensor' h, osz_normal' h,
    osz_tensor' h (normal R D none Word.empty ⊗ real (gl R D) X₁), e1]

/-- The list of readings of the encodings of `R_i R_j`, from the blocks of `e`. -/
def pairList (r : FlatCat d) (E : Decompositions κ Λ R D) : Option κ → Option κ → List (Option κ × FM)
  | none, none => [(none, fid 1)]
  | none, some l' => (E.blocks none l').map fun y => (y.1, r.read y.2.2)
  | some l, none => (E.blocks none l).map fun x => (x.1, r.read x.2.2)
  | some l, some l' => (E.blocks none l).flatMap fun x => (E.blocks x.1 l').map fun y =>
      (y.1, fmul (dsz r R y.1) (dsz r R x.1 * dsz r R (some l')) (dsz r R (some l) * dsz r R (some l'))
        (r.read y.2.2) (fkron (dsz r R x.1) (dsz r R (some l)) (dsz r R (some l')) (dsz r R (some l'))
          (r.read x.2.2) (fid (dsz r R (some l')))))

/-- **The encodings of a word of two names**, read: the blocks of `e_{0,i}` followed by those of
`e_{k,j}`. -/
theorem read_encodings_pair (i j : Option κ) :
    (encodings P E (.tensor (wordOf (Λ := Λ) i) (wordOf j))).map (fun b => (b.1, r.read b.2.2)) =
      pairList r E i j := by
  rw [read_encodings_tensor h]
  have u1 : dsz r R none = 1 := osz_unit' h
  rcases i with _ | l <;> rcases j with _ | l'
  · simp only [wordOf, encRd_empty h, List.flatMap_cons, List.flatMap_nil, List.map_cons, List.map_nil,
      List.append_nil, pairList, wsz, real_empty, osz_unit' h, u1, mul_one, fkron_fid]
    rw [fmul_fid_left (boxed_fid _)]
  · simp only [wordOf, encRd_empty h, encRd_letter h, List.flatMap_cons, List.flatMap_nil, List.map_map,
      Function.comp_def, List.append_nil, pairList, wsz, real_empty, osz_unit' h, u1, one_mul, fkron_fid]
    refine List.map_congr_left fun y _ => ?_
    congr 1
    exact fmul_fid_right ((read_boxed_block h y).mono rfl (by simp [osz_tensor' h, osz_unit' h]))
  · simp only [wordOf, encRd_empty h, encRd_letter h, List.flatMap_map, List.map_cons, List.map_nil,
      pairList, wsz, real_empty, osz_unit' h, mul_one, fkron_fid]
    rw [← List.map_eq_flatMap]
    refine List.map_congr_left fun x _ => ?_
    have hb := read_boxed_block h x
    simp only [osz_tensor' h, osz_unit' h, one_mul] at hb
    rw [fkron_one_right hb, fmul_fid_left hb]
  · simp only [wordOf, encRd_letter h, List.flatMap_map, List.map_map, Function.comp_def, pairList, wsz]

end SymPlGH.Decision.Even.Cert
