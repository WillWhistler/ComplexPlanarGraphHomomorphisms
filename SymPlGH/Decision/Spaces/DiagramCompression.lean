module

public import SymPlGH.Decision.Spaces.Diagram

/-!
# Compressing typed diagrams to the range of a projection at the boundary

Sections 13 and 14 (pattern restriction there is a single linear map, and whenever every pattern variable is
reached, the product needs no interior regular cut; the opening is applied once at a fixed root reading of an
actual frame bundle and not adjoined to the palette).

Two readings of the same typed generators: a *full* one with letter dimensions `df` and a *compressed*
one with letter dimensions `dc`, related at every letter by an isometry `κ a : dc a → df a`. On a word the
compression `wordCompression X` is the Kronecker product of the letter isometries, and `projW X = κ κᴴ` the
projection onto its range.

A full map `F : X → Y` is *rooted* when `P_Y F P_X = P_Y F` (the projection at the input is absorbed by the
one at the output) and *two-sided* when `P_Y F = F P_X`. When every generator is rooted, and the
compressed reading of every generator is the compression `κ_Yᴴ F κ_X` of its full reading, then the
compressed reading of every diagram built from generators, identities, coherence maps, compositions,
tensor products, and adjoints of two-sided diagrams (`Rooted`, `TwoSided`) is the compression of the
full reading of the same diagram (`rooted_compress`). The adjoint is restricted: the adjoint of a rooted
map that is not two-sided (a counit after a unit) closes a strand whose inner projection is not reached
by the boundary.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Decision.Spaces

open Word OrderedCoordinateMatrix
open scoped Matrix Kronecker

variable {L : Type} {G : Word L → Word L → Type}

/-- **The diagrams all of whose maps are two-sided**: generators marked two-sided, coherence maps,
compositions, tensor products and adjoints. -/
inductive Diagram.TwoSided (two : ∀ {X Y : Word L}, G X Y → Prop) : ∀ {X Y : Word L}, Diagram G X Y → Prop
  | gen {X Y} (g : G X Y) : two g → Diagram.TwoSided two (.gen g)
  | id (X) : Diagram.TwoSided two (.id X)
  | assoc (X Y Z) : Diagram.TwoSided two (.assoc X Y Z)
  | unitL (X) : Diagram.TwoSided two (.unitL X)
  | unitR (X) : Diagram.TwoSided two (.unitR X)
  | comp {X Y Z} {D : Diagram G X Y} {E : Diagram G Y Z} :
      Diagram.TwoSided two D → Diagram.TwoSided two E → Diagram.TwoSided two (.comp D E)
  | tensor {X Y Z W} {D : Diagram G X Y} {E : Diagram G Z W} :
      Diagram.TwoSided two D → Diagram.TwoSided two E → Diagram.TwoSided two (.tensor D E)
  | adjoint {X Y} {D : Diagram G X Y} : Diagram.TwoSided two D → Diagram.TwoSided two (.adjoint D)

/-- **The rooted diagrams**: two-sided diagrams, all generators, compositions and tensor products. -/
inductive Diagram.Rooted (two : ∀ {X Y : Word L}, G X Y → Prop) : ∀ {X Y : Word L}, Diagram G X Y → Prop
  | two {X Y} {D : Diagram G X Y} : Diagram.TwoSided two D → Diagram.Rooted two D
  | gen {X Y} (g : G X Y) : Diagram.Rooted two (.gen g)
  | comp {X Y Z} {D : Diagram G X Y} {E : Diagram G Y Z} :
      Diagram.Rooted two D → Diagram.Rooted two E → Diagram.Rooted two (.comp D E)
  | tensor {X Y Z W} {D : Diagram G X Y} {E : Diagram G Z W} :
      Diagram.Rooted two D → Diagram.Rooted two E → Diagram.Rooted two (.tensor D E)

variable (dc df : L → ℕ) (κl : ∀ a, Matrix (Fin (df a)) (Fin (dc a)) ℂ)

/-- The compression of a word: the Kronecker product of the letter isometries. -/
def wordCompression : (X : Word L) → Matrix (Index df X) (Index dc X) ℂ
  | .empty => 1
  | .letter a => κl a
  | .tensor X Y => wordCompression X ⊗ₖ wordCompression Y

/-- The projection onto the range of the compression of a word. -/
def projW (X : Word L) : Matrix (Index df X) (Index df X) ℂ := wordCompression dc df κl X * (wordCompression dc df κl X)ᴴ

variable {dc df κl}

/-- If every letter compression is an isometry, so is the compression of every word. -/
theorem wordCompression_iso (iso : ∀ a, (κl a)ᴴ * κl a = 1) : ∀ X : Word L, (wordCompression dc df κl X)ᴴ * wordCompression dc df κl X = 1
  | .empty => by simp [wordCompression]
  | .letter a => iso a
  | .tensor X Y => by
    change (wordCompression dc df κl X ⊗ₖ wordCompression dc df κl Y)ᴴ * (wordCompression dc df κl X ⊗ₖ wordCompression dc df κl Y) = 1
    rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, wordCompression_iso iso X, wordCompression_iso iso Y,
      Matrix.one_kronecker_one]

/-- The word projection is self-adjoint. -/
theorem projW_adj (X : Word L) : (projW dc df κl X)ᴴ = projW dc df κl X := by
  rw [projW, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose]

/-- The word projection of a tensor of words is the Kronecker product of the projections. -/
theorem projW_tensor (X Y : Word L) :
    projW dc df κl (.tensor X Y) = projW dc df κl X ⊗ₖ projW dc df κl Y := by
  change (wordCompression dc df κl X ⊗ₖ wordCompression dc df κl Y) * (wordCompression dc df κl X ⊗ₖ wordCompression dc df κl Y)ᴴ = _
  rw [Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul]
  rfl

/-- A permutation of coordinates natural for the compressions is compressed to the same permutation and
commutes with the projections. -/
theorem compress_ofEquiv {If Ic Jf Jc : Type} [Fintype If] [Fintype Ic] [Fintype Jf] [Fintype Jc]
    [DecidableEq If] [DecidableEq Ic] [DecidableEq Jf] [DecidableEq Jc]
    (κX : Matrix If Ic ℂ) (κY : Matrix Jf Jc ℂ) (isoY : κYᴴ * κY = 1) (ef : If ≃ Jf) (ec : Ic ≃ Jc)
    (nat : ∀ j x, κY j (ec x) = κX (ef.symm j) x) :
    κYᴴ * ofEquiv ef * κX = ofEquiv ec ∧ κY * κYᴴ * ofEquiv ef = ofEquiv ef * (κX * κXᴴ) := by
  have h1 : ofEquiv ef * κX = κY * ofEquiv ec := by
    rw [ofEquiv_mul, mul_ofEquiv]
    ext j x
    exact (nat j x).symm
  have h2 : (ofEquiv ef)ᴴ * κY = κX * (ofEquiv ec)ᴴ := by
    rw [ofEquiv_adj, ofEquiv_adj, ofEquiv_mul, mul_ofEquiv]
    ext i y
    simp only [Matrix.submatrix_apply, Equiv.symm_symm, id]
    have := nat (ef i) (ec.symm y)
    rw [Equiv.apply_symm_apply, Equiv.symm_apply_apply] at this
    exact this
  refine ⟨?_, ?_⟩
  · rw [Matrix.mul_assoc, h1, ← Matrix.mul_assoc, isoY, Matrix.one_mul]
  · have h3 : κYᴴ * ofEquiv ef = ofEquiv ec * κXᴴ := by
      have := congrArg Matrix.conjTranspose h2
      rwa [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose, Matrix.conjTranspose_mul,
        Matrix.conjTranspose_conjTranspose] at this
    rw [Matrix.mul_assoc, h3, ← Matrix.mul_assoc, ← h1, Matrix.mul_assoc]

section Steps

variable {If Ic Jf Jc Kf Kc : Type} [Fintype If] [Fintype Ic] [Fintype Jf] [Fintype Jc] [Fintype Kf] [Fintype Kc]
  [DecidableEq Kc]

omit [Fintype Ic] in
/-- Composition of compressions when the second map is rooted. -/
theorem compress_comp (κX : Matrix If Ic ℂ) (κY : Matrix Jf Jc ℂ) (κZ : Matrix Kf Kc ℂ)
    (isoZ : κZᴴ * κZ = 1) (FD : Matrix Jf If ℂ) (FE : Matrix Kf Jf ℂ)
    (hE : κZ * κZᴴ * FE * (κY * κYᴴ) = κZ * κZᴴ * FE) :
    (κZᴴ * FE * κY) * (κYᴴ * FD * κX) = κZᴴ * (FE * FD) * κX := by
  have absorb : κZᴴ = κZᴴ * (κZ * κZᴴ) := by rw [← Matrix.mul_assoc, isoZ, Matrix.one_mul]
  calc (κZᴴ * FE * κY) * (κYᴴ * FD * κX) = κZᴴ * (FE * (κY * κYᴴ)) * FD * κX := by
        simp only [Matrix.mul_assoc]
    _ = κZᴴ * (κZ * κZᴴ) * (FE * (κY * κYᴴ)) * FD * κX := by rw [← absorb]
    _ = κZᴴ * (κZ * κZᴴ * FE * (κY * κYᴴ)) * FD * κX := by simp only [Matrix.mul_assoc]
    _ = κZᴴ * (κZ * κZᴴ * FE) * FD * κX := by rw [hE]
    _ = κZᴴ * (κZ * κZᴴ) * FE * FD * κX := by simp only [Matrix.mul_assoc]
    _ = κZᴴ * (FE * FD) * κX := by rw [← absorb]; simp only [Matrix.mul_assoc]

/-- Rootedness of a composite of rooted maps. -/
theorem rooted_comp (PX : Matrix If If ℂ) (PY : Matrix Jf Jf ℂ) (PZ : Matrix Kf Kf ℂ)
    (FD : Matrix Jf If ℂ) (FE : Matrix Kf Jf ℂ) (hD : PY * FD * PX = PY * FD) (hE : PZ * FE * PY = PZ * FE) :
    PZ * (FE * FD) * PX = PZ * (FE * FD) := by
  calc PZ * (FE * FD) * PX = PZ * FE * FD * PX := by simp only [Matrix.mul_assoc]
    _ = PZ * FE * PY * FD * PX := by rw [hE]
    _ = PZ * FE * (PY * FD * PX) := by simp only [Matrix.mul_assoc]
    _ = PZ * FE * (PY * FD) := by rw [hD]
    _ = PZ * FE * PY * FD := by simp only [Matrix.mul_assoc]
    _ = PZ * FE * FD := by rw [hE]
    _ = PZ * (FE * FD) := by simp only [Matrix.mul_assoc]

end Steps

variable (G) in
/-- The alphabet of a reading of the generators. -/
abbrev readAlphabet (d : L → ℕ) (read : ∀ {X Y : Word L}, G X Y → Mat d X Y) : Alphabet L :=
  ⟨d, G, read⟩

/-- **Compression of rooted diagrams** (Sections 13 and 17): when the compressed reading of every
generator is the compression of its full reading, every generator is rooted and the marked ones are
two-sided, the compressed reading of a rooted diagram is the compression of the full reading of the same
diagram, and the full reading is rooted (two-sided for a two-sided diagram). -/
theorem compress_diagram (iso : ∀ a, (κl a)ᴴ * κl a = 1)
    (readc : ∀ {X Y : Word L}, G X Y → Mat dc X Y) (readf : ∀ {X Y : Word L}, G X Y → Mat df X Y)
    (two : ∀ {X Y : Word L}, G X Y → Prop)
    (gen : ∀ {X Y : Word L} (g : G X Y), readc g = (wordCompression dc df κl Y)ᴴ * readf g * wordCompression dc df κl X)
    (rooted : ∀ {X Y : Word L} (g : G X Y),
      projW dc df κl Y * readf g * projW dc df κl X = projW dc df κl Y * readf g)
    (twoSided : ∀ {X Y : Word L} (g : G X Y), two g →
      projW dc df κl Y * readf g = readf g * projW dc df κl X) :
    (∀ {X Y : Word L} (D : Diagram G X Y), D.TwoSided two →
      (readAlphabet G dc readc).read' D =
          (wordCompression dc df κl Y)ᴴ * (readAlphabet G df readf).read' D * wordCompression dc df κl X ∧
        projW dc df κl Y * (readAlphabet G df readf).read' D =
          (readAlphabet G df readf).read' D * projW dc df κl X) ∧
    (∀ {X Y : Word L} (D : Diagram G X Y), D.Rooted two →
      (readAlphabet G dc readc).read' D =
          (wordCompression dc df κl Y)ᴴ * (readAlphabet G df readf).read' D * wordCompression dc df κl X ∧
        projW dc df κl Y * (readAlphabet G df readf).read' D * projW dc df κl X =
          projW dc df κl Y * (readAlphabet G df readf).read' D) := by
  have idem : ∀ X : Word L, projW dc df κl X * projW dc df κl X = projW dc df κl X := fun X => by
    rw [projW, Matrix.mul_assoc, ← Matrix.mul_assoc (wordCompression dc df κl X)ᴴ, wordCompression_iso iso X, Matrix.one_mul]
  have T : ∀ {X Y : Word L} (D : Diagram G X Y), D.TwoSided two →
      (readAlphabet G dc readc).read' D =
          (wordCompression dc df κl Y)ᴴ * (readAlphabet G df readf).read' D * wordCompression dc df κl X ∧
        projW dc df κl Y * (readAlphabet G df readf).read' D =
          (readAlphabet G df readf).read' D * projW dc df κl X := by
    intro X Y D h
    induction h with
    | gen g hg => exact ⟨gen g, twoSided g hg⟩
    | id X =>
      refine ⟨?_, ?_⟩
      · change (1 : Matrix _ _ ℂ) = (wordCompression dc df κl X)ᴴ * 1 * wordCompression dc df κl X
        rw [Matrix.mul_one, wordCompression_iso iso X]
      · change projW dc df κl X * 1 = 1 * projW dc df κl X
        rw [Matrix.mul_one, Matrix.one_mul]
    | assoc X Y Z =>
      have h := compress_ofEquiv (wordCompression dc df κl (.tensor (.tensor X Y) Z)) (wordCompression dc df κl (.tensor X (.tensor Y Z)))
        (wordCompression_iso iso _) (Equiv.prodAssoc _ _ _) (Equiv.prodAssoc _ _ _) (by
          rintro ⟨a, b, c⟩ ⟨⟨p, r⟩, s⟩
          simp [wordCompression, Matrix.kroneckerMap_apply, mul_assoc])
      exact ⟨h.1.symm, h.2⟩
    | unitL X =>
      have h := compress_ofEquiv (wordCompression dc df κl (.tensor .empty X)) (wordCompression dc df κl X)
        (wordCompression_iso iso _) (Equiv.uniqueProd _ Unit) (Equiv.uniqueProd _ Unit) (by
          rintro a ⟨⟨⟩, p⟩
          simp [wordCompression, Matrix.kroneckerMap_apply])
      exact ⟨h.1.symm, h.2⟩
    | unitR X =>
      have h := compress_ofEquiv (wordCompression dc df κl (.tensor X .empty)) (wordCompression dc df κl X)
        (wordCompression_iso iso _) (Equiv.prodUnique _ Unit) (Equiv.prodUnique _ Unit) (by
          rintro a ⟨p, ⟨⟩⟩
          simp [wordCompression, Matrix.kroneckerMap_apply])
      exact ⟨h.1.symm, h.2⟩
    | @comp X Y Z D E _ _ ihD ihE =>
      refine ⟨?_, ?_⟩
      · change (readAlphabet G dc readc).read' E * (readAlphabet G dc readc).read' D = _
        rw [ihD.1, ihE.1]
        refine compress_comp _ _ _ (wordCompression_iso iso Z) _ _ ?_
        have hE' : projW dc df κl Z * (readAlphabet G df readf).read' E * projW dc df κl Y =
            projW dc df κl Z * (readAlphabet G df readf).read' E := by
          rw [ihE.2, Matrix.mul_assoc, idem]
        simpa only [projW] using hE'
      · change projW dc df κl Z * ((readAlphabet G df readf).read' E * (readAlphabet G df readf).read' D) =
          (readAlphabet G df readf).read' E * (readAlphabet G df readf).read' D * projW dc df κl X
        rw [← Matrix.mul_assoc, ihE.2, Matrix.mul_assoc, ihD.2, Matrix.mul_assoc]
    | @tensor X Y Z W D E _ _ ihD ihE =>
      refine ⟨?_, ?_⟩
      · change (readAlphabet G dc readc).read' D ⊗ₖ (readAlphabet G dc readc).read' E =
          (wordCompression dc df κl Y ⊗ₖ wordCompression dc df κl W)ᴴ *
            ((readAlphabet G df readf).read' D ⊗ₖ (readAlphabet G df readf).read' E) *
            (wordCompression dc df κl X ⊗ₖ wordCompression dc df κl Z)
        rw [ihD.1, ihE.1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
      · change projW dc df κl (.tensor Y W) *
            ((readAlphabet G df readf).read' D ⊗ₖ (readAlphabet G df readf).read' E) =
          ((readAlphabet G df readf).read' D ⊗ₖ (readAlphabet G df readf).read' E) * projW dc df κl (.tensor X Z)
        rw [projW_tensor, projW_tensor, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul, ihD.2, ihE.2]
    | @adjoint X Y D _ ih =>
      refine ⟨?_, ?_⟩
      · change ((readAlphabet G dc readc).read' D)ᴴ =
          (wordCompression dc df κl X)ᴴ * ((readAlphabet G df readf).read' D)ᴴ * wordCompression dc df κl Y
        rw [ih.1, Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose,
          Matrix.mul_assoc]
      · change projW dc df κl X * ((readAlphabet G df readf).read' D)ᴴ =
          ((readAlphabet G df readf).read' D)ᴴ * projW dc df κl Y
        have := congrArg Matrix.conjTranspose ih.2
        rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_mul, projW_adj, projW_adj] at this
        exact this.symm
  refine ⟨T, ?_⟩
  intro X Y D h
  induction h with
  | two h =>
    obtain ⟨a, b⟩ := T _ h
    refine ⟨a, ?_⟩
    rw [b, Matrix.mul_assoc, idem]
  | gen g => exact ⟨gen g, rooted g⟩
  | @comp X Y Z D E _ _ ihD ihE =>
    refine ⟨?_, ?_⟩
    · change (readAlphabet G dc readc).read' E * (readAlphabet G dc readc).read' D = _
      rw [ihD.1, ihE.1]
      exact compress_comp _ _ _ (wordCompression_iso iso Z) _ _ ihE.2
    · exact rooted_comp _ _ _ _ _ ihD.2 ihE.2
  | @tensor X Y Z W D E _ _ ihD ihE =>
    refine ⟨?_, ?_⟩
    · change (readAlphabet G dc readc).read' D ⊗ₖ (readAlphabet G dc readc).read' E =
        (wordCompression dc df κl Y ⊗ₖ wordCompression dc df κl W)ᴴ *
          ((readAlphabet G df readf).read' D ⊗ₖ (readAlphabet G df readf).read' E) *
          (wordCompression dc df κl X ⊗ₖ wordCompression dc df κl Z)
      rw [ihD.1, ihE.1, Matrix.conjTranspose_kronecker, ← Matrix.mul_kronecker_mul, ← Matrix.mul_kronecker_mul]
    · change projW dc df κl (.tensor Y W) *
          ((readAlphabet G df readf).read' D ⊗ₖ (readAlphabet G df readf).read' E) * projW dc df κl (.tensor X Z) =
        projW dc df κl (.tensor Y W) * ((readAlphabet G df readf).read' D ⊗ₖ (readAlphabet G df readf).read' E)
      simp only [projW_tensor, ← Matrix.mul_kronecker_mul]
      rw [ihD.2, ihE.2]

end SymPlGH.Decision.Spaces
