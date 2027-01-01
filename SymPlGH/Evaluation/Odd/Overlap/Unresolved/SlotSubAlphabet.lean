module

public import SymPlGH.Evaluation.Odd.Overlap.Unresolved.SlotBasisChange
public import SymPlGH.Evaluation.Odd.Overlap.Coordinates.WordGraded

/-!
# A sub-alphabet of site types

Theorem 15.22: the coordinates are chosen on the labelled spin
spaces only.

For a map `φ : Fin n → Fin S'.types`, `subAlphabet S' φ` has the types `Fin n` with the spin
dimensions and parities of their images. Words over it are read in `S'` through `φ`: index tuples
(`toS'`), graded embeddings (`embedH_toS'`), the modulus property of graded products of group bases
(`modulus_of_map`), changes of basis (`basisChange_eq_lbc`), valid lists and concatenated
coordinates.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Overlap

namespace SlotChange

open Matrix
open GradedDensity (SpinIdx idxList)
open Structure
open scoped BigOperators

variable (S' : SiteAlphabet) {n : ℕ} (φ : Fin n → Fin S'.types)

/-- The sub-alphabet along `φ`. -/
abbrev subAlphabet : SiteAlphabet where
  types := n
  spin i := S'.spin (φ i)
  parity i := S'.parity (φ i)

variable {S' φ}

/-- Index tuples of a word of the sub-alphabet read in `S'`. -/
def toS' : ∀ w : List (Fin n), SpinIdx (subAlphabet S' φ) w → SpinIdx S' (w.map φ)
  | [], _ => ()
  | _ :: w, a => (a.1, toS' w a.2)

/-- The inverse reading. -/
def ofS' : ∀ w : List (Fin n), SpinIdx S' (w.map φ) → SpinIdx (subAlphabet S' φ) w
  | [], _ => ()
  | _ :: w, a => (a.1, ofS' w a.2)

/-- Passing to the full alphabet and back recovers a sub-alphabet index. -/
theorem ofS'_toS' : ∀ (w : List (Fin n)) (a : SpinIdx (subAlphabet S' φ) w), ofS' w (toS' w a) = a
  | [], _ => rfl
  | _ :: w, a => Prod.ext rfl (ofS'_toS' w a.2)

/-- Passing to the sub-alphabet and back recovers a full alphabet index. -/
theorem toS'_ofS' : ∀ (w : List (Fin n)) (a : SpinIdx S' (w.map φ)), toS' w (ofS' w a) = a
  | [], _ => rfl
  | _ :: w, a => Prod.ext rfl (toS'_ofS' w a.2)

/-- The reading as an equivalence. -/
def spinEquiv (w : List (Fin n)) : SpinIdx (subAlphabet S' φ) w ≃ SpinIdx S' (w.map φ) where
  toFun := toS' w
  invFun := ofS' w
  left_inv := ofS'_toS' w
  right_inv := toS'_ofS' w

/-- Passing to the full alphabet keeps the entries of an index. -/
theorem idxList_toS' : ∀ (w : List (Fin n)) (a : SpinIdx (subAlphabet S' φ) w),
    idxList (toS' w a) = idxList a
  | [], _ => rfl
  | _ :: w, a => by
    change a.1.val :: idxList (toS' w a.2) = a.1.val :: idxList a.2
    rw [idxList_toS' w a.2]

/-- Graded embeddings agree on the sub-alphabet and the full alphabet. -/
theorem embedH_toS' : ∀ (w : List (Fin n)) (p : ℕ) (e : ZMod 2) (y : ℕ → ℕ → ℂ)
    (a b : SpinIdx (subAlphabet S' φ) w),
    embedH (w.map φ) p e y (toS' w a) (toS' w b) = embedH (S := subAlphabet S' φ) w p e y a b
  | [], _, _, _, _, _ => rfl
  | _ :: w, 0, e, y, a, b => by
    change y a.1.val b.1.val * (if toS' w a.2 = toS' w b.2 then 1 else 0) =
      y a.1.val b.1.val * (if a.2 = b.2 then 1 else 0)
    by_cases h : a.2 = b.2
    · simp [h]
    · have h' : toS' w a.2 ≠ toS' w b.2 := fun h' => h (by
        simpa [ofS'_toS'] using congrArg (ofS' w) h')
      simp [h, h']
  | _ :: w, p + 1, e, y, a, b => by
    change (if a.1 = b.1 then Algebra.Super.sgn (e * S'.parity _ a.1.val) else 0) *
        embedH (w.map φ) p e y (toS' w a.2) (toS' w b.2) =
      (if a.1 = b.1 then Algebra.Super.sgn (e * S'.parity _ a.1.val) else 0) *
        embedH (S := subAlphabet S' φ) w p e y a.2 b.2
    rw [embedH_toS' w p e y a.2 b.2]

/-- `star v ⬝ᵥ (U v)` does not change under a reindexing. -/
theorem expect_reindex {ι κ : Type} [Fintype ι] [Fintype κ] (e : ι ≃ κ) (v : κ → ℂ)
    (U : Matrix κ κ ℂ) :
    star (v ∘ e) ⬝ᵥ (U.submatrix e e *ᵥ (v ∘ e)) = star v ⬝ᵥ (U *ᵥ v) := by
  simp only [dotProduct, mulVec, submatrix_apply, Function.comp_apply, Pi.star_apply]
  rw [← e.sum_comp (fun j => star (v j) * ∑ k, U j k * v k)]
  refine Finset.sum_congr rfl fun i _ => ?_
  first | refine congrArg (HMul.hMul _) ?_ | refine congrArg (HSMul.hSMul _) ?_ | congr 1
  exact e.sum_comp (fun k => U (e i) k * v k)

/-- The modulus property of a vector and an operator is preserved by reindexing. -/
theorem modulus_reindex {ι κ : Type} [Fintype ι] [Fintype κ] [DecidableEq ι] [DecidableEq κ] (e : ι ≃ κ) (v : κ → ℂ)
    (U : Matrix κ κ ℂ) (h : ModulusZeroOrNorm v U) : ModulusZeroOrNorm (v ∘ e) (U.submatrix e e) := by
  have h1 := expect_reindex e v U
  have h2 := expect_reindex e v 1
  rw [submatrix_one_equiv, one_mulVec, one_mulVec] at h2
  unfold ModulusZeroOrNorm at h ⊢
  rw [h1, h2]
  exact h

section Groups

variable (P : Fin S'.types → Prop) (G : ∀ f, P f → GroupBasis S' f) (hφ : ∀ i, P (φ i))

/-- The group bases of the sub-alphabet. -/
def subG (P : Fin S'.types → Prop) (G : ∀ f, P f → GroupBasis S' f) (hφ : ∀ i, P (φ i))
    (i : Fin n) : GroupBasis (subAlphabet S' φ) i where
  D := (G (φ i) (hφ i)).D
  group := (G (φ i) (hφ i)).group
  fintype := (G (φ i) (hφ i)).fintype
  decEq := (G (φ i) (hφ i)).decEq
  u := (G (φ i) (hφ i)).u
  deg := (G (φ i) (hφ i)).deg
  basis := (G (φ i) (hφ i)).basis
  card := (G (φ i) (hφ i)).card

/-- A group element read at an equal type. -/
def castD (P : Fin S'.types → Prop) (G : ∀ f, P f → GroupBasis S' f) :
    ∀ {f f' : Fin S'.types} (_ : f = f') (hf : P f) (hf' : P f'), (G f hf).D → (G f' hf').D
  | _, _, rfl, _, _, x => x

/-- Casting a group basis element along an equality of types keeps its matrix and degree. -/
theorem castD_u (P : Fin S'.types → Prop) (G : ∀ f, P f → GroupBasis S' f) :
    ∀ {f f' : Fin S'.types} (h : f = f') (hf : P f) (hf' : P f') (x : (G f hf).D),
    natMat ((G f' hf').u (castD P G h hf hf' x)) = natMat ((G f hf).u x) ∧
      (G f' hf').deg (castD P G h hf hf' x) = (G f hf).deg x
  | _, _, rfl, _, _, _ => ⟨rfl, rfl⟩

/-- **The modulus property read on the sub-alphabet.** -/
theorem modulus_of_map (w : List (Fin n)) (v : List ℕ → ℂ) (w' : List (Fin S'.types))
    (hw : w.map φ = w') (hP : ∀ f ∈ w', P f)
    (hmod : ∀ g : (p : Fin w'.length) → (G w'[p] (hP _ (List.getElem_mem p.isLt))).D,
      ModulusZeroOrNorm (fun a : SpinIdx S' w' => v (idxList a))
        (List.ofFn fun p => embedAt w' p ((G w'[p] (hP _ (List.getElem_mem p.isLt))).u (g p))).prod)
    (g : (p : Fin w.length) → (subG P G hφ w[p]).D) :
    ModulusZeroOrNorm (fun a : SpinIdx (subAlphabet S' φ) w => v (idxList a))
      (List.ofFn fun p => embedAt (S := subAlphabet S' φ) w p ((subG P G hφ w[p]).u (g p))).prod := by
  subst hw
  have hlen : (w.map φ).length = w.length := List.length_map _
  have hty : ∀ p : Fin (w.map φ).length, φ w[Fin.cast hlen p] = (w.map φ)[p] := fun p => by
    simp
  let g' : (p : Fin (w.map φ).length) → (G (w.map φ)[p] (hP _ (List.getElem_mem p.isLt))).D :=
    fun p => castD P G (hty p) (hφ _) _ (g (Fin.cast hlen p))
  have hm := modulus_reindex (spinEquiv (φ := φ) w) _ _ (hmod g')
  have hv : ((fun a : SpinIdx S' (w.map φ) => v (idxList a)) ∘ spinEquiv (φ := φ) w) =
      fun a => v (idxList a) := by
    funext a; simp [spinEquiv, idxList_toS']
  rw [hv] at hm
  convert hm using 1
  -- the graded products agree after reindexing
  let e := spinEquiv (φ := φ) w
  have hfac : ∀ p : Fin (w.map φ).length,
      (embedAt (w.map φ) p ((G (w.map φ)[p] (hP _ (List.getElem_mem p.isLt))).u (g' p))).submatrix
        e e = embedAt (S := subAlphabet S' φ) w (Fin.cast hlen p) ((subG P G hφ w[Fin.cast hlen p]).u (g (Fin.cast hlen p))) := by
    intro p
    obtain ⟨hu, hd⟩ := castD_u P G (hty p) (hφ _) (hP _ (List.getElem_mem p.isLt))
      (g (Fin.cast hlen p))
    rw [ShiftClock.embedAt_homog _ _ _ _
        (fun a b h => (G _ _).basis.homogeneous (g' p) a b h),
      ShiftClock.embedAt_homog _ _ _ _
        (fun a b h => (subG P G hφ _).basis.homogeneous (g (Fin.cast hlen p)) a b h)]
    ext a b
    simp only [submatrix_apply]
    change embedH (w.map φ) p.val _ _ (toS' w a) (toS' w b) = _
    rw [embedH_toS']
    simp only [g'] at hu hd ⊢
    rw [hu, hd]
    rfl
  have hprod : ∀ (l : List (Matrix (SpinIdx S' (w.map φ)) (SpinIdx S' (w.map φ)) ℂ)),
      l.prod.submatrix e e = (l.map fun M => M.submatrix e e).prod := by
    intro l
    induction l with
    | nil => simp [submatrix_one_equiv]
    | cons M l ih => rw [List.prod_cons, List.map_cons, List.prod_cons, ← ih,
        submatrix_mul_equiv]
  rw [hprod, List.map_ofFn]
  rw [List.ofFn_congr hlen]
  congr 1
  congr 1
  funext p
  exact (hfac (Fin.cast hlen.symm p)).symm

end Groups

/-! ## Changes of basis, valid lists, coordinates -/

/-- **A change of basis on the sub-alphabet is a change of basis on lists.** -/
theorem basisChange_eq_lbc (bb : Fin S'.types → ℕ → ℕ → ℂ)
    (B : (i : Fin n) → SiteMat (subAlphabet S' φ) i)
    (hbb : ∀ i (a b : Fin (S'.spin (φ i))), bb (φ i) a.val b.val = B i a b) :
    ∀ (w : List (Fin n)) (g : List ℕ → ℂ) (b : SpinIdx (subAlphabet S' φ) w),
      basisChange (S := subAlphabet S' φ) B w (fun a => g (idxList a)) b = lbc bb (w.map φ) g (idxList b)
  | [], g, b => rfl
  | t :: w, g, b => by
    change ∑ a : Fin (S'.spin (φ t)), star (B t a b.1) *
        basisChange (S := subAlphabet S' φ) B w (fun c => g (a.val :: idxList c)) b.2 =
      ∑ a : Fin (S'.spin (φ t)), star (bb (φ t) a.val b.1.val) *
        lbc bb (w.map φ) (fun zs => g (a.val :: zs)) (idxList b.2)
    refine Finset.sum_congr rfl fun a _ => ?_
    rw [hbb, basisChange_eq_lbc bb B hbb w (fun zs => g (a.val :: zs)) b.2]

/-- The valid assignments of a word over the sub-alphabet are those of its image. -/
theorem validLists_map : ∀ w : List (Fin n),
    Factor.validLists (S := S') (w.map φ) = Factor.validLists (S := subAlphabet S' φ) w
  | [] => rfl
  | t :: w => by
    have h1 : Factor.validLists (S := S') ((t :: w).map φ) =
        (Finset.range (S'.spin (φ t)) ×ˢ Factor.validLists (S := S') (w.map φ)).image
          fun p => p.1 :: p.2 := rfl
    have h2 : Factor.validLists (S := subAlphabet S' φ) (t :: w) =
        (Finset.range (S'.spin (φ t)) ×ˢ Factor.validLists (S := subAlphabet S' φ) w).image
          fun p => p.1 :: p.2 := rfl
    rw [h1, h2, validLists_map w]

/-- Every valid assignment is the index list of a spin index. -/
theorem exists_idxList_of_mem {S : SiteAlphabet} :
    ∀ {w : List (Fin S.types)} {ℓ : List ℕ}, ℓ ∈ Factor.validLists w → ∃ b : SpinIdx S w, idxList b = ℓ
  | [], ℓ, h => ⟨(), by
      simp [Factor.validLists, blockMarginal.validLists] at h
      exact h.symm⟩
  | t :: w, ℓ, h => by
    have hv : Factor.validLists (t :: w) =
        (Finset.range (S.spin t) ×ˢ Factor.validLists w).image fun p => p.1 :: p.2 := rfl
    rw [hv] at h
    obtain ⟨⟨c, y⟩, hcy, rfl⟩ := Finset.mem_image.mp h
    obtain ⟨hc, hy⟩ := Finset.mem_product.mp hcy
    obtain ⟨b, hb⟩ := exists_idxList_of_mem hy
    exact ⟨(⟨c, Finset.mem_range.mp hc⟩, b), by simp [idxList, hb]⟩

/-- **Concatenated coordinates read on the sub-alphabet.** -/
theorem concatCoords_map {M : ℕ} (rank' : Fin S'.types → ℕ)
    (coord' : (f : Fin S'.types) → ℕ → (Fin (rank' f) → ZMod M))
    (rankR : Fin n → ℕ) (coordR : (i : Fin n) → ℕ → (Fin (rankR i) → ZMod M))
    (hr : ∀ i, rank' (φ i) = rankR i)
    (hc : ∀ i a (j : Fin (rank' (φ i))), coord' (φ i) a j = coordR i a (Fin.cast (hr i) j)) :
    ∀ (w : List (Fin n)) (ℓ : List ℕ),
      concatCoords (S' := S') rank' coord' (w.map φ) ℓ =
        concatCoords (S' := subAlphabet S' φ) rankR coordR w ℓ
  | [], ℓ => by cases ℓ <;> rfl
  | t :: w, [] => rfl
  | t :: w, a :: as => by
    funext i
    simp only [List.map_cons, concatCoords]
    rw [concatCoords_map rank' coord' rankR coordR hr hc w as]
    by_cases h : i < rankR t
    · have h' : i < rank' (φ t) := by rw [hr t]; exact h
      simp only [h, h', ↓reduceDIte]
      rw [hc]
      rfl
    · have h' : ¬ i < rank' (φ t) := by rw [hr t]; exact h
      simp only [h, ↓reduceDIte, hr t]

end SlotChange

end SymPlGH.Evaluation.Odd.Overlap
