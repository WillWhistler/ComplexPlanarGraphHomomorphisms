module

public import SymPlGH.Decision.Diagram.WordDecode

/-!
# Literal expressions through carrier words

Section 43: each letter is represented by an isometry `ι` into a word on an alphabet of carriers with
coordinate duals; `ω(X), ι_X` are the concatenated encoding and tensor isometry of a word, and `ι^*ι = 1` is
put on each internal strand. A letter `a` has a carrier word `ew a` and an encoding `em a`, a matrix of size
`wsize nLc (ew a) × nL a`. A word `X` has the carrier word `carWord ew X` (`ω(X)`) and the tensor isometry `carIso X`
(`ι_X`); a map `t : X → Y` has the encoded map `carConj X Y t = ι_Y t ι_X^*`.

* `carIso_iso`: the tensor isometry of a word is an isometry when the encodings of the letters are;
* `carConj_comp`, `carConj_tensor`, `carConj_adj`, `carConj_zero`, `carConj_add`, `carConj_smul`: the encoded maps
  compose, tensor, take adjoints and sums as the maps do;
* `carConj_fid`, `litGen_carConj_fid`: the identity of a word goes to the projector `ι_X ι_X^*`, the tensor of the
  encoded identities of its letters; the coherence maps go to that projector after the carrier coherence maps;
* `litGen_carConj`: every literal expression over a base is encoded into a literal expression over a carrier base,
  when the encoded generators and the encoded identities of the letters are.
-/

@[expose] public section

noncomputable section

set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Diagram

open SymPlGH.Decision.Compile SymPlGH.Decision.Spaces

variable {Λ κ Λc κc : Type} (nL : Λ ⊕ κ → ℕ) (nLc : Λc ⊕ κc → ℕ)
  (ew : Λ ⊕ κ → Word (Λc ⊕ κc)) (em : Λ ⊕ κ → FM)

/-- **The carrier word of a word** (Theorem 43.4, `ω(X)`): every letter replaced by its carrier word. -/
def carWord : Word (Λ ⊕ κ) → Word (Λc ⊕ κc)
  | .empty => .empty
  | .letter a => ew a
  | .tensor X Y => .tensor (carWord X) (carWord Y)

/-- **The tensor isometry of a word** (Theorem 43.4, `ι_X`): the Kronecker product of the encodings of its letters, of
size `wsize nLc (carWord ew X) × wsize nL X`. -/
def carIso : Word (Λ ⊕ κ) → FM
  | .empty => fid 1
  | .letter a => em a
  | .tensor X Y =>
      fkron (wsize nLc (carWord ew X)) (wsize nL X) (wsize nLc (carWord ew Y)) (wsize nL Y) (carIso X) (carIso Y)

/-- **The encoded map** `ι_Y t ι_X^*` of a map `t : X → Y`. -/
def carConj (X Y : Word (Λ ⊕ κ)) (t : FM) : FM :=
  fmul (wsize nLc (carWord ew Y)) (wsize nL Y) (wsize nLc (carWord ew X)) (carIso nL nLc ew em Y)
    (fmul (wsize nL Y) (wsize nL X) (wsize nLc (carWord ew X)) t
      (fadj (wsize nLc (carWord ew X)) (wsize nL X) (carIso nL nLc ew em X)))

variable {nL nLc ew em}

/-- An isometry cancels against its adjoint on the left. -/
theorem fmul_iso_cancel {r n c : ℕ} {I : FM} (hI : fmul r n r (fadj n r I) I = fid r) {W : FM}
    (hW : Boxed r c W) : fmul r n c (fadj n r I) (fmul n r c I W) = W := by
  rw [← fmul_assoc, hI, fmul_fid_left hW]

/-! ### The tensor isometries -/

section Iso

variable (hbox : ∀ a, Boxed (wsize nLc (ew a)) (nL a) (em a))
include hbox

/-- The carrier identification of every word is boxed at the carrier size by the word size. -/
theorem boxed_carIso : ∀ X : Word (Λ ⊕ κ),
    Boxed (wsize nLc (carWord ew X)) (wsize nL X) (carIso nL nLc ew em X)
  | .empty => boxed_fid 1
  | .letter a => hbox a
  | .tensor _ _ => boxed_fkron _ _ _ _ _ _

variable (hiso : ∀ a, fmul (nL a) (wsize nLc (ew a)) (nL a) (fadj (wsize nLc (ew a)) (nL a) (em a)) (em a) = fid (nL a))
include hiso

/-- **The tensor isometry of a word is an isometry**: `ι_X^* ι_X = 1`. -/
theorem carIso_iso : ∀ X : Word (Λ ⊕ κ),
    fmul (wsize nL X) (wsize nLc (carWord ew X)) (wsize nL X)
      (fadj (wsize nLc (carWord ew X)) (wsize nL X) (carIso nL nLc ew em X)) (carIso nL nLc ew em X) =
      fid (wsize nL X)
  | .empty => by
    simp only [carIso, carWord, wsize]
    rw [fadj_fid, fmul_fid_left (boxed_fid 1)]
  | .letter a => hiso a
  | .tensor X Y => by
    simp only [carIso, carWord, wsize]
    rw [fadj_fkron, fmul_fkron, carIso_iso X, carIso_iso Y, fkron_fid]

end Iso

/-! ### The encoded maps -/

/-- **The encoded maps compose** (`ι^*ι = 1` on the middle strand). -/
theorem carConj_comp {Y : Word (Λ ⊕ κ)} (hY : fmul (wsize nL Y) (wsize nLc (carWord ew Y)) (wsize nL Y)
      (fadj (wsize nLc (carWord ew Y)) (wsize nL Y) (carIso nL nLc ew em Y)) (carIso nL nLc ew em Y) =
      fid (wsize nL Y))
    (X Z : Word (Λ ⊕ κ)) (t s : FM) :
    fmul (wsize nLc (carWord ew Z)) (wsize nLc (carWord ew Y)) (wsize nLc (carWord ew X))
      (carConj nL nLc ew em Y Z s) (carConj nL nLc ew em X Y t) =
      carConj nL nLc ew em X Z (fmul (wsize nL Z) (wsize nL Y) (wsize nL X) s t) := by
  simp only [carConj, fmul_assoc]
  rw [fmul_iso_cancel hY (boxed_fmul _ _ _ _ _)]

/-- **The encoded maps tensor as the maps do.** -/
theorem carConj_tensor (X Y X' Y' : Word (Λ ⊕ κ)) (t s : FM) :
    carConj nL nLc ew em (.tensor X X') (.tensor Y Y')
      (fkron (wsize nL Y) (wsize nL X) (wsize nL Y') (wsize nL X') t s) =
      fkron (wsize nLc (carWord ew Y)) (wsize nLc (carWord ew X)) (wsize nLc (carWord ew Y'))
        (wsize nLc (carWord ew X')) (carConj nL nLc ew em X Y t) (carConj nL nLc ew em X' Y' s) := by
  simp only [carConj, carIso, carWord, wsize]
  rw [fadj_fkron, fmul_fkron, fmul_fkron]

/-- **The adjoint of an encoded map is the encoded adjoint.** -/
theorem carConj_adj {X : Word (Λ ⊕ κ)} (hX : Boxed (wsize nLc (carWord ew X)) (wsize nL X) (carIso nL nLc ew em X))
    (Y : Word (Λ ⊕ κ)) (t : FM) :
    fadj (wsize nLc (carWord ew Y)) (wsize nLc (carWord ew X)) (carConj nL nLc ew em X Y t) =
      carConj nL nLc ew em Y X (fadj (wsize nL Y) (wsize nL X) t) := by
  unfold carConj
  rw [fadj_fmul, fadj_fmul, fadj_fadj hX, fmul_assoc]

/-- Conjugating zero through the carriers gives zero. -/
theorem carConj_zero (X Y : Word (Λ ⊕ κ)) : carConj nL nLc ew em X Y 0 = 0 := by
  unfold carConj
  rw [fmul_zero_left, fmul_zero_right]

/-- Conjugating through the carriers is additive. -/
theorem carConj_add (X Y : Word (Λ ⊕ κ)) (t s : FM) :
    carConj nL nLc ew em X Y (t + s) = carConj nL nLc ew em X Y t + carConj nL nLc ew em X Y s := by
  unfold carConj
  rw [fmul_add_left, fmul_add_right]

/-- Conjugating through the carriers commutes with scalars. -/
theorem carConj_smul (X Y : Word (Λ ⊕ κ)) (c : ℂ) (t : FM) :
    carConj nL nLc ew em X Y (c • t) = c • carConj nL nLc ew em X Y t := by
  unfold carConj
  rw [fmul_smul_left, fmul_smul_right]

/-! ### The coherence maps -/

section Coh

variable (hbox : ∀ a, Boxed (wsize nLc (ew a)) (nL a) (em a))
include hbox

/-- The encoded associator: the projector after the carrier associator. -/
theorem carConj_assoc (X Y Z : Word (Λ ⊕ κ)) :
    carConj nL nLc ew em (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z))
      (fid (wsize nL X * (wsize nL Y * wsize nL Z))) =
      fmul (wsize nLc (carWord ew X) * (wsize nLc (carWord ew Y) * wsize nLc (carWord ew Z)))
        (wsize nLc (carWord ew X) * (wsize nLc (carWord ew Y) * wsize nLc (carWord ew Z)))
        (wsize nLc (carWord ew X) * wsize nLc (carWord ew Y) * wsize nLc (carWord ew Z))
        (carConj nL nLc ew em (.tensor X (.tensor Y Z)) (.tensor X (.tensor Y Z))
          (fid (wsize nL X * (wsize nL Y * wsize nL Z))))
        (fid (wsize nLc (carWord ew X) * (wsize nLc (carWord ew Y) * wsize nLc (carWord ew Z)))) := by
  simp only [carConj, carIso, carWord, wsize]
  rw [← fkron_assoc, Nat.mul_assoc (wsize nLc (carWord ew X)), Nat.mul_assoc (wsize nL X),
    fmul_fid_right (boxed_fmul _ _ _ _ _)]

/-- The encoded left unitor: the projector after the carrier left unitor. -/
theorem carConj_lunitor (X : Word (Λ ⊕ κ)) :
    carConj nL nLc ew em (.tensor .empty X) X (fid (wsize nL X)) =
      fmul (wsize nLc (carWord ew X)) (wsize nLc (carWord ew X)) (1 * wsize nLc (carWord ew X))
        (carConj nL nLc ew em X X (fid (wsize nL X))) (fid (wsize nLc (carWord ew X))) := by
  have hb := boxed_carIso hbox X
  simp only [carConj, carIso, carWord, wsize]
  rw [fkron_one_left hb, Nat.one_mul, Nat.one_mul, fmul_fid_right (boxed_fmul _ _ _ _ _)]

/-- The encoded right unitor: the projector after the carrier right unitor. -/
theorem carConj_runitor (X : Word (Λ ⊕ κ)) :
    carConj nL nLc ew em (.tensor X .empty) X (fid (wsize nL X)) =
      fmul (wsize nLc (carWord ew X)) (wsize nLc (carWord ew X)) (wsize nLc (carWord ew X) * 1)
        (carConj nL nLc ew em X X (fid (wsize nL X))) (fid (wsize nLc (carWord ew X))) := by
  have hb := boxed_carIso hbox X
  simp only [carConj, carIso, carWord, wsize]
  rw [fkron_one_right hb, Nat.mul_one, Nat.mul_one, fmul_fid_right (boxed_fmul _ _ _ _ _)]

end Coh

/-! ### The transfer -/

section Transfer

variable {base : Word (Λ ⊕ κ) → Word (Λ ⊕ κ) → FM → Prop} {baseC : Word (Λc ⊕ κc) → Word (Λc ⊕ κc) → FM → Prop}

/-- **The projector of a word is a literal expression over the carrier base**: the tensor of the encoded identities
of its letters. -/
theorem litGen_carConj_fid
    (hid : ∀ a, LitGen nLc baseC (ew a) (ew a) (carConj nL nLc ew em (.letter a) (.letter a) (fid (nL a)))) :
    ∀ X : Word (Λ ⊕ κ),
      LitGen nLc baseC (carWord ew X) (carWord ew X) (carConj nL nLc ew em X X (fid (wsize nL X)))
  | .empty => by
    have h := LitGen.id (nL' := nLc) (base := baseC) (Word.empty : Word (Λc ⊕ κc))
    simp only [carConj, carIso, carWord, wsize]
    rw [fadj_fid, fmul_fid_left (boxed_fid 1), fmul_fid_left (boxed_fid 1)]
    exact h
  | .letter a => hid a
  | .tensor X Y => by
    have h := LitGen.tensor (litGen_carConj_fid hid X) (litGen_carConj_fid hid Y)
    rw [← carConj_tensor, fkron_fid] at h
    exact h

variable (hbox : ∀ a, Boxed (wsize nLc (ew a)) (nL a) (em a))
  (hiso : ∀ a, fmul (nL a) (wsize nLc (ew a)) (nL a) (fadj (wsize nLc (ew a)) (nL a) (em a)) (em a) = fid (nL a))
  (hid : ∀ a, LitGen nLc baseC (ew a) (ew a) (carConj nL nLc ew em (.letter a) (.letter a) (fid (nL a))))
  (hgen : ∀ X Y t, base X Y t → LitGen nLc baseC (carWord ew X) (carWord ew Y) (carConj nL nLc ew em X Y t))
include hbox hiso hid hgen

/-- **Transfer of literal expressions through the carrier words** (Section 43: the encoded state `ι_β s` is obtained
from the empty state by insertions of primitive states, with `ι^*ι = 1` on each internal strand): when every letter
is encoded by an isometry, every literal expression over a base whose encoded generators and encoded letter
identities are literal expressions over the carrier base is encoded into a literal expression over the carrier
base. -/
theorem litGen_carConj {X Y : Word (Λ ⊕ κ)} {t : FM} (ht : LitGen nL base X Y t) :
    LitGen nLc baseC (carWord ew X) (carWord ew Y) (carConj nL nLc ew em X Y t) := by
  induction ht with
  | base h => exact hgen _ _ _ h
  | id X => exact litGen_carConj_fid hid X
  | @comp X Y Z t s _ _ ih₁ ih₂ =>
    have h := LitGen.comp ih₁ ih₂
    rwa [carConj_comp (carIso_iso hbox hiso Y)] at h
  | @tensor X Y X' Y' t s _ _ ih₁ ih₂ =>
    rw [carConj_tensor]
    exact LitGen.tensor ih₁ ih₂
  | @adjoint X Y t _ ih =>
    rw [← carConj_adj (boxed_carIso hbox X)]
    exact LitGen.adjoint ih
  | zero X Y =>
    rw [carConj_zero]
    exact LitGen.zero _ _
  | add _ _ ih₁ ih₂ =>
    rw [carConj_add]
    exact LitGen.add ih₁ ih₂
  | smul c _ ih =>
    rw [carConj_smul]
    exact LitGen.smul c ih
  | assoc X Y Z =>
    rw [carConj_assoc hbox]
    exact LitGen.comp (LitGen.assoc _ _ _) (litGen_carConj_fid hid (.tensor X (.tensor Y Z)))
  | lunitor X =>
    rw [carConj_lunitor hbox]
    exact LitGen.comp (LitGen.lunitor _) (litGen_carConj_fid hid X)
  | runitor X =>
    rw [carConj_runitor hbox]
    exact LitGen.comp (LitGen.runitor _) (litGen_carConj_fid hid X)

end Transfer

end SymPlGH.Decision.Diagram
