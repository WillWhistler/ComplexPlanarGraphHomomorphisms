module

public import SymPlGH.Evaluation.Frames.WordPoint
public import SymPlGH.Decision.Spaces.Ordinary

/-!
# Every literal map of an ordinary reading is intertwined by the opening

See Lemma 13.19. For an ordinary reading of given generators on
`n + 2` points, every generated literal map `M` is intertwined by the opening of words with a
physical map `g` in a prescribed family of physical maps (closed under composition, tensor product
and adjoint, and containing the coherence maps, the unit, the product and the self-passage of the
code), provided each given generator is (`WordOpening.ordinary_intertwined`). The proof is the
linear closure of the generated maps (`Alphabet.homSpan_le`) applied to the intertwined pairs.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Frames

open Matrix SymPlGH.CopyPartition SymPlGH.Decision.Spaces
open scoped Matrix Kronecker
open OrderedCoordinateMatrix

namespace WordOpening

variable {n : ℕ} (R : Matrix (Fin 2 → Fin (n + 2)) (Fin 2 → Fin (n + 2)) ℂ) (square : R * R = 1)
  (braid : SatisfiesAdjacentBraid R) (self : Rᴴ = R)
  (fix : ∀ c x, R x (fun _ => c) = if x = (fun _ => c) then 1 else 0)
  (natural : SatisfiesCopyNaturality R)

local notation "I[" w "]" => Word.Index (fun _ : Bool => n + 2) w
local notation "O" => Subtype.val (physicalDistinctTupleProjection (n := n) R square braid self fix natural)

/-- The literal maps intertwined with a physical map of a prescribed family. -/
def intertwinedSpan (Q : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ)
    (Gen : ∀ X Y : Word Bool, Submodule ℂ (Matrix I[Y] I[X] ℂ)) (X Y : Word Bool) :
    Submodule ℂ (Matrix I[Y] I[X] ℂ) where
  carrier := {M | ∃ g ∈ Gen X Y, Intertwines R square braid self fix natural Q M g}
  add_mem' := by
    rintro M M' ⟨g, hg, h⟩ ⟨g', hg', h'⟩
    exact ⟨g + g', (Gen X Y).add_mem hg hg', h.add h'⟩
  zero_mem' := ⟨0, (Gen X Y).zero_mem, Intertwines.zero X Y⟩
  smul_mem' := by
    rintro c M ⟨g, hg, h⟩
    exact ⟨c • g, (Gen X Y).smul_mem c hg, h.smul c⟩

/-- The ordinary reading of the coevaluation is the literal multiplication applied to the unit, as
    a column. -/
theorem coev_eq {G : Word Bool → Word Bool → Type}
    (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y) (b : Bool) :
    (stdRead (n + 2) t (Std.coev b) :
      Matrix (Fin (n + 2) × Fin (n + 2)) Unit ℂ) = (litMul (n := n))ᴴ * unitVector (n := n) := by
  ext ⟨a, b'⟩ u
  simp only [stdRead, Matrix.of_apply, Matrix.mul_apply, Matrix.conjTranspose_apply, litMul,
    unitVector, mul_one]
  by_cases h : a = b'
  · subst h
    rw [Finset.sum_eq_single a (fun j _ hj => by simp [Ne.symm hj]) (by simp)]
    simp
  · rw [Finset.sum_eq_zero (fun j _ => by
      have hj' : ¬ (a = j ∧ b' = j) := fun hj => h (hj.1.trans hj.2.symm)
      simp only [hj', ↓reduceIte, star_zero])]
    simp [h]

/-- The ordinary reading of the evaluation is the unit row composed with the literal
    multiplication. -/
theorem ev_eq {G : Word Bool → Word Bool → Type}
    (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y) (b : Bool) :
    (stdRead (n + 2) t (Std.ev b) : Matrix Unit (Fin (n + 2) × Fin (n + 2)) ℂ) =
      (unitVector (n := n))ᴴ * litMul (n := n) := by
  have h := congrArg Matrix.conjTranspose (coev_eq t (!b))
  rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_conjTranspose] at h
  rw [← h]
  ext u ⟨a, b'⟩
  simp only [stdRead, Matrix.of_apply, Matrix.conjTranspose_apply]
  by_cases hab : a = b' <;> simp [hab]

/-- **Every literal map of an ordinary reading is intertwined by the opening** with a physical map
of the prescribed family, when every given generator is. -/
theorem ordinary_intertwined {G : Word Bool → Word Bool → Type}
    (t : ∀ {X Y : Word Bool}, G X Y → Word.Mat (fun _ => n + 2) X Y)
    (Q : Matrix (Fin (n + 2) → Fin (n + 2)) (Fin (n + 2) → Fin (n + 2)) ℂ)
    (hQ : QComm R square braid self fix natural Q) (idem : Q * Q = Q) (adjQ : Qᴴ = Q)
    (left : O * Q = Q) (right : Q * O = Q)
    (Gen : ∀ X Y : Word Bool, Submodule ℂ (Matrix I[Y] I[X] ℂ))
    (gComp : ∀ {X Y Z : Word Bool} {g : Matrix I[Y] I[X] ℂ} {h : Matrix I[Z] I[Y] ℂ},
      g ∈ Gen X Y → h ∈ Gen Y Z → h * g ∈ Gen X Z)
    (gTensor : ∀ {X Y Z W : Word Bool} {g : Matrix I[Y] I[X] ℂ} {h : Matrix I[W] I[Z] ℂ},
      g ∈ Gen X Y → h ∈ Gen Z W →
        (g ⊗ₖ h : Matrix I[.tensor Y W] I[.tensor X Z] ℂ) ∈ Gen (.tensor X Z) (.tensor Y W))
    (gAdj : ∀ {X Y : Word Bool} {g : Matrix I[Y] I[X] ℂ}, g ∈ Gen X Y → gᴴ ∈ Gen Y X)
    (gOne : ∀ X : Word Bool, (1 : Matrix I[X] I[X] ℂ) ∈ Gen X X)
    (gAssoc : ∀ X Y Z : Word Bool, ofEquiv (Equiv.prodAssoc I[X] I[Y] I[Z]) ∈
      Gen (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)))
    (gUnitL : ∀ X : Word Bool, ofEquiv (Equiv.uniqueProd I[X] Unit) ∈ Gen (.tensor .empty X) X)
    (gUnitR : ∀ X : Word Bool, ofEquiv (Equiv.prodUnique I[X] Unit) ∈ Gen (.tensor X .empty) X)
    (gMul : ∀ a b c : Bool, litMul (n := n) ∈ Gen (.tensor (.letter a) (.letter b)) (.letter c))
    (gUnit : ∀ b : Bool, unitVector (n := n) ∈ Gen .empty (.letter b))
    (gFlip : ∀ a b : Bool, R.submatrix (twoCodeIndex (Fin (n + 2))).symm (twoCodeIndex (Fin (n + 2))).symm ∈
      Gen (.tensor (.letter a) (.letter b)) (.tensor (.letter b) (.letter a)))
    (given : ∀ {X Y : Word Bool} (g : G X Y),
      ∃ h ∈ Gen X Y, Intertwines R square braid self fix natural Q (t g) h)
    (X Y : Word Bool) (M : Matrix I[Y] I[X] ℂ) (hM : M ∈ (ordinary (n + 2) G t).homSpan X Y) :
    ∃ g ∈ Gen X Y, Intertwines R square braid self fix natural Q M g := by
  have unitQ (b : Bool) := (intertwines_unit R square braid self fix natural b).restrict hQ right
  have mulQ (a b c : Bool) := (intertwines_mul R square braid self fix natural a b c).restrict hQ right
  refine (ordinary (n + 2) G t).homSpan_le (intertwinedSpan R square braid self fix natural Q Gen)
    ?_ ?_ ?_ ?_ ?_ ?_ ?_ ?_ X Y hM
  · intro X Y g
    cases g with
    | given g => exact given g
    | coev b =>
      refine ⟨(litMul (n := n))ᴴ * unitVector (n := n), gComp (gUnit b) (gAdj (gMul b (!b) b)), ?_⟩
      change Intertwines R square braid self fix natural Q
        (stdRead (n + 2) t (Std.coev b) : Matrix (Fin (n + 2) × Fin (n + 2)) Unit ℂ) _
      rw [coev_eq]
      exact (unitQ b).comp idem ((mulQ b (!b) b).adjoint adjQ left right)
    | ev b =>
      refine ⟨(unitVector (n := n))ᴴ * litMul (n := n), gComp (gMul (!b) b b) (gAdj (gUnit b)), ?_⟩
      change Intertwines R square braid self fix natural Q
        (stdRead (n + 2) t (Std.ev b) : Matrix Unit (Fin (n + 2) × Fin (n + 2)) ℂ) _
      rw [ev_eq]
      exact (mulQ (!b) b b).comp idem ((unitQ b).adjoint adjQ left right)
    | flip a b =>
      exact ⟨_, gFlip a b, (intertwines_flip R square braid self fix natural a b).restrict hQ right⟩
  · exact fun X => ⟨1, gOne X, intertwines_one hQ X⟩
  · exact fun X Y Z => ⟨_, gAssoc X Y Z, intertwines_assoc hQ X Y Z⟩
  · exact fun X => ⟨_, gUnitL X, intertwines_unitL R square braid self fix natural hQ X⟩
  · exact fun X => ⟨_, gUnitR X, intertwines_unitR R square braid self fix natural hQ X⟩
  · rintro X Y Z g h ⟨g', hg', hg⟩ ⟨h', hh', hh⟩
    exact ⟨h' * g', gComp hg' hh', hg.comp idem hh⟩
  · rintro X Y Z W g h ⟨g', hg', hg⟩ ⟨h', hh', hh⟩
    exact ⟨g' ⊗ₖ h', gTensor hg' hh', hg.tensor hh⟩
  · rintro X Y g ⟨g', hg', hg⟩
    exact ⟨g'ᴴ, gAdj hg', hg.adjoint adjQ left right⟩

end WordOpening

end SymPlGH.Evaluation.Frames
