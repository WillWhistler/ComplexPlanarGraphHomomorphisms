module

public import SymPlGH.Evaluation.Odd.Record.PhysicalFrameCoherence
public import SymPlGH.Evaluation.Odd.Record.Opened.OpenedAdjoint

@[expose] public section

attribute [local simp] Function.swap

/-!
# The mirrors of the structural generators

See Lemma 17.24. The adjoints of the structural generators of the planar
maps (the concatenation of words after a reference and after two references, the splitting and the dropping of the
empty word) are permutations of coordinates, and they are realized by the adjoint diagrams of the palette
(`physHolds_appendRowsAdj`, `physHolds_appendColsAdj`, `physHolds_splitAdj`, `physHolds_dropAdj`).
-/

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix Shape SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Word PhysicalFrame OrderedCoordinateMatrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker BigOperators

variable {L : ExactFieldPresentation} {R : RecordDatum L} {q : ℕ} {PF : PhysicalFrame R q}

local notation "⟦" s "⟧" => Idx R.Reg R.letterDim s

/-- The adjoint of a permutation of coordinates is the inverse permutation. -/
theorem adj_one_submatrix {Z X Y : Type} [DecidableEq Z] (f : X → Z) (g : Y → Z) :
    R.adj ((1 : Matrix Z Z L.K).submatrix f g) = (1 : Matrix Z Z L.K).submatrix g f := by
  ext i j
  simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.submatrix_apply, Matrix.one_apply]
  by_cases h : f j = g i
  · simp only [h, ↓reduceIte, map_one]
  · simp only [h, Ne.symm h, ↓reduceIte, map_zero]

/-- **The splitting of a word after a reference, mirrored, is realized** by the adjoint diagram of the
concatenation. -/
theorem physHolds_appendRowsAdj (v v' : List (Fin R.letters)) :
    PhysHolds PF (m := 0) (s := .prod .ref (.word (v ++ v'))) (t := .prod .ref (.prod (.word v) (.word v')))
      fun _ => R.adj ((1 : Matrix (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v'))
        (R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) L.K).submatrix
        (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v')) id) := by
  rw [adj_one_submatrix]
  apply physHolds_perm (s := .prod .ref (.word (v ++ v'))) (t := .prod .ref (.prod (.word v) (.word v')))
    (Z := R.Reg × (WordIdx R.letterDim v × WordIdx R.letterDim v')) id
    (Equiv.prodCongr (Equiv.refl R.Reg) (appendEquiv R.letterDim v v'))
  rintro ⟨⟨p, β⟩, ⟨⟩⟩
  refine ⟨(⟨p, β⟩, ((), ())), rfl, .tensor (.id _) (.adjoint (PF.concatDiag v v')),
    (Equiv.refl _).prodCongr (PF.concatEquiv v v').symm, fun i => ?_, ?_, ?_⟩
  · change Fin.append (PF.blockSort β) (Fin.append Fin.elim0 Fin.elim0) i =
      Fin.append (PF.blockSort β) Fin.elim0 (Fin.cast rfl i)
    have hi : i.val < p := i.isLt
    rw [show i = Fin.castAdd (0 + 0) ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left,
      show Fin.cast rfl (Fin.castAdd (0 + 0) ⟨i.val, hi⟩) = Fin.castAdd 0 ⟨i.val, hi⟩ from Fin.ext rfl,
      Fin.append_left]
  · change PF.B.read' (.id _) ⊗ₖ (PF.B.read' (PF.concatDiag v v'))ᴴ = _
    rw [PF.read_concatDiag, ofEquiv_conjTranspose, Alphabet.read', one_kronecker_ofEquiv]
    rfl
  · rintro ⟨i, ⟨x₁, x₂⟩⟩ u u' hu ⟨c, z⟩
    have e₁ : TypedLegs.left u' = TypedLegs.left u := Subtype.ext (funext fun l => by
      rw [TypedLegs.left_val, TypedLegs.left_val, hu]
      exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    have hz := PF.lettersChart_concat v v' ((appendEquiv R.letterDim v v').symm (x₁, x₂))
      ((PF.concatEquiv v v').symm z).1 ((PF.concatEquiv v v').symm z).2
    rw [Prod.mk.eta] at hz
    erw [Equiv.apply_symm_apply, Equiv.apply_symm_apply] at hz
    change PF.blockOpen β (i, u.left) c *
        (PF.lettersChart v x₁ ((PF.concatEquiv v v').symm z).1 *
          PF.lettersChart v' x₂ ((PF.concatEquiv v v').symm z).2) =
      PF.blockOpen β (i, u'.left) c *
        PF.lettersChart (v ++ v') ((appendEquiv R.letterDim v v').symm (x₁, x₂)) z
    rw [e₁]
    erw [hz]

/-- **The concatenation of a word after two references, mirrored, is realized** by the concatenation diagram. -/
theorem physHolds_appendColsAdj (w w' : List (Fin R.letters)) :
    PhysHolds PF (m := 0) (s := .prod (.prod .ref .ref) (.prod (.word w) (.word w')))
      (t := .prod (.prod .ref .ref) (.word (w ++ w')))
      fun _ => R.adj ((1 : Matrix ((R.Reg × R.Reg) × (WordIdx R.letterDim w × WordIdx R.letterDim w'))
        ((R.Reg × R.Reg) × (WordIdx R.letterDim w × WordIdx R.letterDim w')) L.K).submatrix id
        (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim w w'))) := by
  rw [adj_one_submatrix]
  apply physHolds_perm (s := .prod (.prod .ref .ref) (.prod (.word w) (.word w')))
    (t := .prod (.prod .ref .ref) (.word (w ++ w')))
    (Z := (R.Reg × R.Reg) × (WordIdx R.letterDim w × WordIdx R.letterDim w'))
    (Equiv.prodCongr (Equiv.refl (R.Reg × R.Reg)) (appendEquiv R.letterDim w w')) (Equiv.refl _)
  rintro ⟨⟨b₁, b₂⟩, ⟨⟨⟩, ⟨⟩⟩⟩
  have hb : Attach.legs PF (s := .prod (.prod .ref .ref) (.word (w ++ w'))) ((b₁, b₂), ()) =
      Attach.legs PF (s := .prod (.prod .ref .ref) (.prod (.word w) (.word w'))) ((b₁, b₂), ((), ())) := rfl
  refine ⟨((b₁, b₂), ()), hb, .tensor (.id _) (PF.concatDiag w w'),
    (Equiv.refl _).prodCongr (PF.concatEquiv w w'), fun i => ?_, ?_, ?_⟩
  · change Fin.append (Fin.append _ _) Fin.elim0 i =
      Fin.append (Fin.append _ _) (Fin.append Fin.elim0 Fin.elim0) (Fin.cast hb i)
    have hi : i.val < b₁.1 + b₂.1 := i.isLt
    rw [show i = Fin.castAdd 0 ⟨i.val, hi⟩ from Fin.ext rfl, Fin.append_left,
      show Fin.cast hb (Fin.castAdd 0 ⟨i.val, hi⟩) = Fin.castAdd (0 + 0) ⟨i.val, hi⟩ from Fin.ext rfl,
      Fin.append_left]
  · change PF.B.read' (.id _) ⊗ₖ PF.B.read' (PF.concatDiag w w') = _
    rw [PF.read_concatDiag, Alphabet.read', one_kronecker_ofEquiv]
    rfl
  · rintro ⟨ij, x⟩ u u' hu ⟨c, ⟨y, y'⟩⟩
    have e₁ : TypedLegs.left u' = TypedLegs.left u := Subtype.ext (funext fun l => by
      rw [TypedLegs.left_val, TypedLegs.left_val, hu]
      exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    change PF.opening (.prod .ref .ref) (b₁, b₂) (ij, u.left) c *
        PF.lettersChart (w ++ w') x (PF.concatEquiv w w' (y, y')) =
      PF.opening (.prod .ref .ref) (b₁, b₂) (ij, u'.left) c *
        (PF.lettersChart w (appendEquiv R.letterDim w w' x).1 y *
          PF.lettersChart w' (appendEquiv R.letterDim w w' x).2 y')
    rw [e₁]
    erw [PF.lettersChart_concat]

/-- **The merging of two empty words is realized** by a unitor of the palette (the mirror of the splitting). -/
theorem physHolds_splitAdj :
    PhysHolds PF (m := 0) (s := .prod (.word []) (.word [])) (t := (Shape.word [] : Shape R.letters))
      fun _ => R.adj (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : L.K)) := by
  have e : R.adj (Matrix.of fun (_ : Unit × Unit) (_ : Unit) => (1 : L.K)) =
      (1 : Matrix Unit Unit L.K).submatrix (Equiv.refl Unit) (fun _ => ()) := by
    ext x y
    simp [RecordDatum.adj]
  rw [e]
  apply physHolds_perm (s := .prod (.word []) (.word [])) (t := (Shape.word [] : Shape R.letters))
    (Z := Unit) (Equiv.refl Unit) (Equiv.uniqueProd Unit Unit)
  rintro ⟨⟨⟩, ⟨⟩⟩
  refine ⟨(), rfl, .unitL _, Equiv.uniqueProd Unit Unit, fun i => i.elim0, ?_, ?_⟩
  · rfl
  · rintro ⟨⟩ u u' _ ⟨⟨⟩, ⟨⟩⟩
    change (1 : ℂ) = 1 * 1
    rw [mul_one]

/-- **The insertion of the empty word after a reference is realized** by a unitor of the palette (the mirror of the
dropping). -/
theorem physHolds_dropAdj :
    PhysHolds PF (m := 0) (s := .ref) (t := (Shape.prod .ref (.word []) : Shape R.letters))
      fun _ => R.adj (Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) := by
  have e : R.adj (Matrix.of fun i (p : R.Reg × Unit) => if i = p.1 then (1 : L.K) else 0) =
      (1 : Matrix R.Reg R.Reg L.K).submatrix (Equiv.prodPUnit R.Reg) id := by
    ext ⟨j, ⟨⟩⟩ i
    simp only [RecordDatum.adj, Matrix.map_apply, Matrix.transpose_apply, Matrix.of_apply, Matrix.submatrix_apply,
      Matrix.one_apply, Equiv.prodPUnit_apply, id]
    by_cases h : i = j
    · simp [h]
    · simp [h, Ne.symm h]
  rw [e]
  apply physHolds_perm (s := .ref) (t := (Shape.prod .ref (.word []) : Shape R.letters)) (Z := R.Reg)
    (Equiv.prodPUnit R.Reg) (Equiv.refl _)
  rintro ⟨p, β⟩
  refine ⟨(⟨p, β⟩, ()), rfl, .adjoint (.unitR _), (Equiv.prodUnique _ Unit).symm, fun i => ?_, ?_, ?_⟩
  · change Fin.append (PF.blockSort β) Fin.elim0 (Fin.cast rfl i) = PF.blockSort β i
    rw [Fin.append_elim0]
    rfl
  · exact ofEquiv_conjTranspose _
  · rintro ⟨i, ⟨⟩⟩ u u' hu c
    have e₁ : u' = TypedLegs.left u := Subtype.ext (funext fun l => by
      rw [TypedLegs.left_val, hu]
      exact congrArg u.1 (Fin.ext (by simp only [Fin.val_cast, Fin.val_castAdd])))
    change PF.blockOpen β (i, u.left) c * 1 = PF.blockOpen β (i, u') c
    rw [e₁, mul_one]

end SymPlGH.Evaluation.Odd.Record
