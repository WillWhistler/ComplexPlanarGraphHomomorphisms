module

public import SymPlGH.Decision.Compile.Bal.OrdPal.LitCat

/-!
# The odd sort encoded in the carrier (Theorem 43.4)

See Theorem 43.4.

The words of the two sorts (`Bool ⊕ Empty`: `A = false`, `X = true`, letters of `q` colours) are encoded in the
words of the carrier (`Unit ⊕ Empty`): `A` is the carrier and `X` the product `A A` (`carW`). A matrix
`J : X → A A` with a left inverse `J⁺` encodes a literal map `t : U → V` as `carEnc U V t = J_V t J⁺_U`, with `J` on
every `X` of `V` and `J⁺` on every `X` of `U` (`legJ`, `legP`).

* The encoding respects composition (`carEnc_comp`, from `J⁺ J = 1`), Kronecker products, sums and scalars. When
  `J⁺ = v J^†` for a nonzero real `v` it respects adjoints up to a nonzero scalar (`carEnc_adj`). It takes the
  identities and the coherence maps to products of `J J⁺` on the letters `X` (`carEnc_id`, `projX`).
* Hence a literal expression of the two sorts over a base is encoded in a literal expression of the carrier over a
  base containing the encodings of the base maps and `J J⁺` (`litGen_carEnc`). When the encodings of the base maps
  are only generated maps of the sweep of the carrier, so are the encodings of all literal expressions and of their
  adjoints (`genL_carEnc`).
* A generated map of the sweep of the two sorts is encoded in a generated map of the sweep of the carrier when the
  encodings of its physical maps are generated: the effect of a primitive state absorbs the factors `J J⁺`
  (`genS_carEnc`).
-/

@[expose] public section

noncomputable section

set_option linter.unusedSectionVars false

namespace SymPlGH.Decision.Compile.Bal.OrdPal

open CategoryTheory MonoidalCategory SymPlGH.Decision.Spaces SymPlGH.Decision.Spaces.Words
open SymPlGH.Decision.Compile SymPlGH.Decision.Diagram SymPlGH.Decision.Rows

/-- The carrier letter. -/
abbrev carL : Unit ⊕ Empty := Sum.inl ()

/-- **The encoding of a word of the two sorts in the carrier**: `A` is the carrier, `X` is `A A`. -/
def carW : Word (Bool ⊕ Empty) → Word (Unit ⊕ Empty)
  | .empty => .empty
  | .letter (.inl false) => .letter carL
  | .letter (.inl true) => .tensor (.letter carL) (.letter carL)
  | .letter (.inr e) => e.elim
  | .tensor U V => .tensor (carW U) (carW V)

/-- The number of letters `X` of a word. -/
def nX : Word (Bool ⊕ Empty) → ℕ
  | .empty => 0
  | .letter (.inl false) => 0
  | .letter (.inl true) => 1
  | .letter (.inr e) => e.elim
  | .tensor U V => nX U + nX V

section Encode

variable (q : ℕ)

/-- The letter sizes of the two sorts. -/
abbrev sz2 : Bool ⊕ Empty → ℕ := fun _ => q

/-- The letter size of the carrier. -/
abbrev sz1 : Unit ⊕ Empty → ℕ := fun _ => q

local notation "ws2" => SymPlGH.Decision.Diagram.wsize (sz2 q)
local notation "ws1" => SymPlGH.Decision.Diagram.wsize (sz1 q)

variable (J Jp : FM)

/-- `J` on every letter `X`, the identity on every letter `A`. -/
def legJ : Word (Bool ⊕ Empty) → FM
  | .empty => fid 1
  | .letter (.inl false) => fid q
  | .letter (.inl true) => J
  | .letter (.inr e) => e.elim
  | .tensor U V => fkron (ws1 (carW U)) (ws2 U) (ws1 (carW V)) (ws2 V)
      (legJ U) (legJ V)

/-- `J⁺` on every letter `X`, the identity on every letter `A`. -/
def legP : Word (Bool ⊕ Empty) → FM
  | .empty => fid 1
  | .letter (.inl false) => fid q
  | .letter (.inl true) => Jp
  | .letter (.inr e) => e.elim
  | .tensor U V => fkron (ws2 U) (ws1 (carW U)) (ws2 V) (ws1 (carW V))
      (legP U) (legP V)

/-- **The encoding of a literal map** `t : U → V`: `J_V t J⁺_U`. -/
def carEnc (U V : Word (Bool ⊕ Empty)) (t : FM) : FM :=
  fmul (ws1 (carW V)) (ws2 V) (ws1 (carW U)) (legJ q J V)
    (fmul (ws2 V) (ws2 U) (ws1 (carW U)) t (legP q Jp U))

/-- `J J⁺` on every letter `X`, the identity on every letter `A`. -/
def projX (W : Word (Bool ⊕ Empty)) : FM :=
  fmul (ws1 (carW W)) (ws2 W) (ws1 (carW W)) (legJ q J W) (legP q Jp W)

variable {q J Jp}

/-- The leg projection of a word is boxed to the sizes of its word and its carrier word. -/
theorem boxed_legP (hJp : Boxed q (q * q) Jp) :
    ∀ W, Boxed (ws2 W) (ws1 (carW W)) (legP q Jp W)
  | .empty => boxed_fid 1
  | .letter (.inl false) => boxed_fid q
  | .letter (.inl true) => hJp
  | .letter (.inr e) => e.elim
  | .tensor _ _ => boxed_fkron _ _ _ _ _ _

/-- The carrier encoding of a map between words is boxed at the carrier sizes. -/
theorem boxed_carEnc (U V : Word (Bool ⊕ Empty)) (t : FM) :
    Boxed (ws1 (carW V)) (ws1 (carW U)) (carEnc q J Jp U V t) := boxed_fmul _ _ _ _ _

/-- **`J⁺ J = 1` on every word** from `J⁺ J = 1` on `X`. -/
theorem legP_legJ (h : fmul q (q * q) q Jp J = fid q) : ∀ W,
    fmul (ws2 W) (ws1 (carW W)) (ws2 W) (legP q Jp W) (legJ q J W) =
      fid (ws2 W)
  | .empty => fmul_fid_left (boxed_fid 1)
  | .letter (.inl false) => fmul_fid_left (boxed_fid q)
  | .letter (.inl true) => h
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    show fmul (ws2 U * ws2 V) (ws1 (carW U) * ws1 (carW V))
      (ws2 U * ws2 V) (fkron _ _ _ _ (legP q Jp U) (legP q Jp V))
        (fkron _ _ _ _ (legJ q J U) (legJ q J V)) = fid (ws2 U * ws2 V)
    rw [fmul_fkron, legP_legJ h U, legP_legJ h V, fkron_fid]

/-- The projection of a tensor word is the Kronecker product of the projections of its factors. -/
theorem projX_tensor (U V : Word (Bool ⊕ Empty)) :
    projX q J Jp (.tensor U V) =
      fkron (ws1 (carW U)) (ws1 (carW U)) (ws1 (carW V)) (ws1 (carW V))
        (projX q J Jp U) (projX q J Jp V) := by
  show fmul (ws1 (carW U) * ws1 (carW V)) (ws2 U * ws2 V)
    (ws1 (carW U) * ws1 (carW V)) (fkron _ _ _ _ (legJ q J U) (legJ q J V))
      (fkron _ _ _ _ (legP q Jp U) (legP q Jp V)) = _
  rw [fmul_fkron]
  rfl

/-- **The encoding respects composition** (`J⁺ J = 1` on the middle word). -/
theorem carEnc_comp (hpj : fmul q (q * q) q Jp J = fid q) {X Y Z : Word (Bool ⊕ Empty)} (s t : FM) :
    carEnc q J Jp X Z (fmul (ws2 Z) (ws2 Y) (ws2 X) s t) =
      fmul (ws1 (carW Z)) (ws1 (carW Y)) (ws1 (carW X))
        (carEnc q J Jp Y Z s) (carEnc q J Jp X Y t) := by
  unfold carEnc
  rw [fmul_assoc (ws1 (carW Z)) (ws2 Z) (ws1 (carW Y)) (ws1 (carW X)),
    fmul_assoc (ws2 Z) (ws2 Y) (ws1 (carW Y)) (ws1 (carW X)),
    ← fmul_assoc (ws2 Y) (ws1 (carW Y)) (ws2 Y) (ws1 (carW X)),
    legP_legJ hpj Y, fmul_fid_left (boxed_fmul _ _ _ _ _),
    ← fmul_assoc (ws2 Z) (ws2 Y) (ws2 X) (ws1 (carW X))]

/-- **The encoding respects Kronecker products.** -/
theorem carEnc_tensor {X Y X' Y' : Word (Bool ⊕ Empty)} (t s : FM) :
    carEnc q J Jp (.tensor X X') (.tensor Y Y')
        (fkron (ws2 Y) (ws2 X) (ws2 Y') (ws2 X') t s) =
      fkron (ws1 (carW Y)) (ws1 (carW X)) (ws1 (carW Y')) (ws1 (carW X'))
        (carEnc q J Jp X Y t) (carEnc q J Jp X' Y' s) := by
  show fmul (ws1 (carW Y) * ws1 (carW Y')) (ws2 Y * ws2 Y')
      (ws1 (carW X) * ws1 (carW X')) (fkron _ _ _ _ (legJ q J Y) (legJ q J Y'))
      (fmul (ws2 Y * ws2 Y') (ws2 X * ws2 X')
        (ws1 (carW X) * ws1 (carW X')) (fkron _ _ _ _ t s)
        (fkron _ _ _ _ (legP q Jp X) (legP q Jp X'))) = _
  rw [fmul_fkron, fmul_fkron]
  rfl

/-- The encoding of zero is zero. -/
theorem carEnc_zero (X Y : Word (Bool ⊕ Empty)) : carEnc q J Jp X Y 0 = 0 := by
  unfold carEnc; rw [fmul_zero_left, fmul_zero_right]

/-- The encoding is additive. -/
theorem carEnc_add (X Y : Word (Bool ⊕ Empty)) (t s : FM) :
    carEnc q J Jp X Y (t + s) = carEnc q J Jp X Y t + carEnc q J Jp X Y s := by
  unfold carEnc; rw [fmul_add_left, fmul_add_right]

/-- The encoding commutes with scalars. -/
theorem carEnc_smul (X Y : Word (Bool ⊕ Empty)) (a : ℂ) (t : FM) :
    carEnc q J Jp X Y (a • t) = a • carEnc q J Jp X Y t := by
  unfold carEnc; rw [fmul_smul_left, fmul_smul_right]

/-- **The encoding of an identity** is `J J⁺` on the letters `X`. -/
theorem carEnc_id (hJp : Boxed q (q * q) Jp) (X : Word (Bool ⊕ Empty)) :
    carEnc q J Jp X X (fid (ws2 X)) = projX q J Jp X := by
  unfold carEnc projX; rw [fmul_fid_left (boxed_legP hJp X)]

/-! ### Adjoints -/

variable {v : ℝ}

/-- When `Jp = v Jᴴ`, the adjoint of the leg projection is `v` to the number of odd letters times
    the leg isometry. -/
theorem fadj_legP (hJ : Boxed (q * q) q J) (hJp : Jp = (v : ℂ) • fadj (q * q) q J) : ∀ W,
    fadj (ws2 W) (ws1 (carW W)) (legP q Jp W) = ((v : ℂ) ^ nX W) • legJ q J W
  | .empty => by
    show fadj 1 1 (fid 1) = ((v : ℂ) ^ 0) • fid 1
    rw [pow_zero, one_smul, fadj_fid]
  | .letter (.inl false) => by
    show fadj q q (fid q) = ((v : ℂ) ^ 0) • fid q
    rw [pow_zero, one_smul, fadj_fid]
  | .letter (.inl true) => by
    show fadj q (q * q) Jp = ((v : ℂ) ^ 1) • J
    rw [hJp, fadj_smul, fadj_fadj hJ, pow_one, Complex.star_def, Complex.conj_ofReal]
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    show fadj (ws2 U * ws2 V) (ws1 (carW U) * ws1 (carW V))
      (fkron _ _ _ _ (legP q Jp U) (legP q Jp V)) = ((v : ℂ) ^ (nX U + nX V)) • fkron _ _ _ _ (legJ q J U)
        (legJ q J V)
    rw [fadj_fkron, fadj_legP hJ hJp U, fadj_legP hJ hJp V, fkron_smul_left, fkron_smul_right, smul_smul,
      pow_add, mul_comm]

/-- When `Jp = v Jᴴ` with `v ≠ 0`, the adjoint of the leg isometry is `v⁻¹` to the number of odd
    letters times the leg projection. -/
theorem fadj_legJ (hv : v ≠ 0) (hJp : Jp = (v : ℂ) • fadj (q * q) q J) : ∀ W,
    fadj (ws1 (carW W)) (ws2 W) (legJ q J W) = (((v : ℂ))⁻¹ ^ nX W) • legP q Jp W
  | .empty => by
    show fadj 1 1 (fid 1) = (((v : ℂ))⁻¹ ^ 0) • fid 1
    rw [pow_zero, one_smul, fadj_fid]
  | .letter (.inl false) => by
    show fadj q q (fid q) = (((v : ℂ))⁻¹ ^ 0) • fid q
    rw [pow_zero, one_smul, fadj_fid]
  | .letter (.inl true) => by
    show fadj (q * q) q J = (((v : ℂ))⁻¹ ^ 1) • Jp
    have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
    rw [hJp, smul_smul, pow_one, inv_mul_cancel₀ hv', one_smul]
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    show fadj (ws1 (carW U) * ws1 (carW V)) (ws2 U * ws2 V)
      (fkron _ _ _ _ (legJ q J U) (legJ q J V)) = (((v : ℂ))⁻¹ ^ (nX U + nX V)) • fkron _ _ _ _ (legP q Jp U)
        (legP q Jp V)
    rw [fadj_fkron, fadj_legJ hv hJp U, fadj_legJ hv hJp V, fkron_smul_left, fkron_smul_right, smul_smul,
      pow_add, mul_comm]

/-- **The encoding respects adjoints up to a nonzero scalar.** -/
theorem carEnc_adj (hJ : Boxed (q * q) q J) (hv : v ≠ 0) (hJp : Jp = (v : ℂ) • fadj (q * q) q J)
    (X Y : Word (Bool ⊕ Empty)) (t : FM) :
    fadj (ws1 (carW Y)) (ws1 (carW X)) (carEnc q J Jp X Y t) =
      ((v : ℂ) ^ nX X * ((v : ℂ))⁻¹ ^ nX Y) • carEnc q J Jp Y X (fadj (ws2 Y) (ws2 X) t) := by
  unfold carEnc
  rw [fadj_fmul, fadj_fmul, fadj_legP hJ hJp X, fadj_legJ hv hJp Y, fmul_smul_left, fmul_smul_right,
    fmul_smul_left, smul_smul,
    fmul_assoc (ws1 (carW X)) (ws2 X) (ws2 Y) (ws1 (carW Y)), mul_comm (((v : ℂ))⁻¹ ^ nX Y)]

/-! ### Literal expressions -/

variable {base2 : Word (Bool ⊕ Empty) → Word (Bool ⊕ Empty) → FM → Prop}
  {base1 : Word (Unit ⊕ Empty) → Word (Unit ⊕ Empty) → FM → Prop}

/-- The products of `J J⁺` on the letters `X` are literal expressions once `J J⁺` is. -/
theorem litGen_projX (hP : LitGen (sz1 q) base1 (carW (.letter (.inl true))) (carW (.letter (.inl true)))
    (fmul (q * q) q (q * q) J Jp)) : ∀ W, LitGen (sz1 q) base1 (carW W) (carW W) (projX q J Jp W)
  | .empty => by
    have e : projX q J Jp .empty = fid (ws1 (carW .empty)) := fmul_fid_left (boxed_fid 1)
    rw [e]
    exact LitGen.id (carW .empty)
  | .letter (.inl false) => by
    have e : projX q J Jp (.letter (.inl false)) = fid (ws1 (carW (.letter (.inl false)))) :=
      fmul_fid_left (boxed_fid q)
    rw [e]
    exact LitGen.id (carW (.letter (.inl false)))
  | .letter (.inl true) => hP
  | .letter (.inr e) => e.elim
  | .tensor U V => by
    rw [projX_tensor]
    exact LitGen.tensor (litGen_projX hP U) (litGen_projX hP V)

/-- **Literal expressions of the two sorts are encoded in literal expressions of the carrier** (Theorem 43.4, the
encodings of Theorem 43.4): over a base of the carrier containing the encodings of the base maps and `J J⁺`. -/
theorem litGen_carEnc (hJ : Boxed (q * q) q J) (hJpb : Boxed q (q * q) Jp) (hv : v ≠ 0)
    (hJp : Jp = (v : ℂ) • fadj (q * q) q J) (hpj : fmul q (q * q) q Jp J = fid q)
    (hbase : ∀ X Y t, base2 X Y t → LitGen (sz1 q) base1 (carW X) (carW Y) (carEnc q J Jp X Y t))
    (hP : LitGen (sz1 q) base1 (carW (.letter (.inl true))) (carW (.letter (.inl true)))
      (fmul (q * q) q (q * q) J Jp))
    {X Y : Word (Bool ⊕ Empty)} {t : FM} (ht : LitGen (sz2 q) base2 X Y t) :
    LitGen (sz1 q) base1 (carW X) (carW Y) (carEnc q J Jp X Y t) := by
  induction ht with
  | base h => exact hbase _ _ _ h
  | id X => rw [carEnc_id hJpb]; exact litGen_projX hP X
  | comp _ _ ih₁ ih₂ => rw [carEnc_comp hpj]; exact LitGen.comp ih₁ ih₂
  | tensor _ _ ih₁ ih₂ => rw [carEnc_tensor]; exact LitGen.tensor ih₁ ih₂
  | @adjoint X Y t _ ih =>
    have hv' : (v : ℂ) ≠ 0 := Complex.ofReal_ne_zero.2 hv
    have hc : ((v : ℂ) ^ nX X * ((v : ℂ))⁻¹ ^ nX Y) ≠ 0 :=
      mul_ne_zero (pow_ne_zero _ hv') (pow_ne_zero _ (inv_ne_zero hv'))
    have e := carEnc_adj hJ hv hJp X Y t
    have e' : carEnc q J Jp Y X (fadj (ws2 Y) (ws2 X) t) =
        ((v : ℂ) ^ nX X * ((v : ℂ))⁻¹ ^ nX Y)⁻¹ •
          fadj (ws1 (carW Y)) (ws1 (carW X)) (carEnc q J Jp X Y t) := by
      rw [e, smul_smul, inv_mul_cancel₀ hc, one_smul]
    rw [e']
    exact LitGen.smul _ (LitGen.adjoint ih)
  | zero X Y => rw [carEnc_zero]; exact LitGen.zero _ _
  | add _ _ ih₁ ih₂ => rw [carEnc_add]; exact LitGen.add ih₁ ih₂
  | smul c _ ih => rw [carEnc_smul]; exact LitGen.smul c ih
  | assoc X Y Z =>
    have hlp : legP q Jp (.tensor (.tensor X Y) Z) = legP q Jp (.tensor X (.tensor Y Z)) :=
      (fkron_assoc (ws2 X) (ws1 (carW X)) (ws2 Y) (ws1 (carW Y)) (ws2 Z) (ws1 (carW Z)) _ _ _).symm
    have hb : Boxed (ws2 X * (ws2 Y * ws2 Z)) (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z)))
        (legP q Jp (.tensor X (.tensor Y Z))) := boxed_legP hJpb (.tensor X (.tensor Y Z))
    have e : carEnc q J Jp (.tensor (.tensor X Y) Z) (.tensor X (.tensor Y Z)) (fid (ws2 X * (ws2 Y * ws2 Z))) =
        fmul (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z))) (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z)))
          (ws1 (carW X) * ws1 (carW Y) * ws1 (carW Z)) (projX q J Jp (.tensor X (.tensor Y Z)))
          (fid (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z)))) := by
      show fmul (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z))) (ws2 X * (ws2 Y * ws2 Z))
          (ws1 (carW X) * ws1 (carW Y) * ws1 (carW Z)) (legJ q J (.tensor X (.tensor Y Z)))
          (fmul (ws2 X * (ws2 Y * ws2 Z)) (ws2 X * ws2 Y * ws2 Z) (ws1 (carW X) * ws1 (carW Y) * ws1 (carW Z))
            (fid (ws2 X * (ws2 Y * ws2 Z))) (legP q Jp (.tensor (.tensor X Y) Z))) =
        fmul (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z))) (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z)))
          (ws1 (carW X) * ws1 (carW Y) * ws1 (carW Z))
          (fmul (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z))) (ws2 X * (ws2 Y * ws2 Z))
            (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z))) (legJ q J (.tensor X (.tensor Y Z)))
            (legP q Jp (.tensor X (.tensor Y Z))))
          (fid (ws1 (carW X) * (ws1 (carW Y) * ws1 (carW Z))))
      rw [hlp, Nat.mul_assoc (ws2 X), Nat.mul_assoc (ws1 (carW X)), fmul_fid_left hb,
        fmul_fid_right (boxed_fmul _ _ _ _ _)]
    rw [e]
    exact LitGen.comp (LitGen.assoc (carW X) (carW Y) (carW Z)) (litGen_projX hP (.tensor X (.tensor Y Z)))
  | lunitor X =>
    have hb := boxed_legP hJpb X
    have hlp : legP q Jp (.tensor .empty X) = legP q Jp X := fkron_one_left hb
    have e : carEnc q J Jp (.tensor .empty X) X (fid (ws2 X)) =
        fmul (ws1 (carW X)) (ws1 (carW X)) (1 * ws1 (carW X)) (projX q J Jp X) (fid (ws1 (carW X))) := by
      show fmul (ws1 (carW X)) (ws2 X) (1 * ws1 (carW X)) (legJ q J X)
          (fmul (ws2 X) (1 * ws2 X) (1 * ws1 (carW X)) (fid (ws2 X)) (legP q Jp (.tensor .empty X))) =
        fmul (ws1 (carW X)) (ws1 (carW X)) (1 * ws1 (carW X))
          (fmul (ws1 (carW X)) (ws2 X) (ws1 (carW X)) (legJ q J X) (legP q Jp X)) (fid (ws1 (carW X)))
      rw [hlp, Nat.one_mul (ws2 X), Nat.one_mul (ws1 (carW X)), fmul_fid_left hb,
        fmul_fid_right (boxed_fmul _ _ _ _ _)]
    rw [e]
    exact LitGen.comp (LitGen.lunitor (carW X)) (litGen_projX hP X)
  | runitor X =>
    have hb := boxed_legP hJpb X
    have hlp : legP q Jp (.tensor X .empty) = legP q Jp X := fkron_one_right hb
    have e : carEnc q J Jp (.tensor X .empty) X (fid (ws2 X)) =
        fmul (ws1 (carW X)) (ws1 (carW X)) (ws1 (carW X) * 1) (projX q J Jp X) (fid (ws1 (carW X))) := by
      show fmul (ws1 (carW X)) (ws2 X) (ws1 (carW X) * 1) (legJ q J X)
          (fmul (ws2 X) (ws2 X * 1) (ws1 (carW X) * 1) (fid (ws2 X)) (legP q Jp (.tensor X .empty))) =
        fmul (ws1 (carW X)) (ws1 (carW X)) (ws1 (carW X) * 1)
          (fmul (ws1 (carW X)) (ws2 X) (ws1 (carW X)) (legJ q J X) (legP q Jp X)) (fid (ws1 (carW X)))
      rw [hlp, Nat.mul_one (ws2 X), Nat.mul_one (ws1 (carW X)), fmul_fid_left hb,
        fmul_fid_right (boxed_fmul _ _ _ _ _)]
    rw [e]
    exact LitGen.comp (LitGen.runitor (carW X)) (litGen_projX hP X)

/-! ### Generated maps of the sweep -/

variable {primL2 : Word (Bool ⊕ Empty) → Set FM} {primL1 : Word (Unit ⊕ Empty) → Set FM}

local notation "R2" => real (letterOn (Bool ⊕ Empty) (sz2 q))
local notation "wsD" => SymPlGH.Decision.Diagram.wsize

/-- **The effect of a primitive state absorbs `J J⁺`**: closing the encoding of a state `σ` against the
encoding of `k` beside the identity gives the encoding of the effect. -/
theorem carEnc_eff (hJpb : Boxed q (q * q) Jp) (hpj : fmul q (q * q) q Jp J = fid q)
    {X X' : Word (Bool ⊕ Empty)} {s k : FM} (hs : Boxed (ws2 X') 1 s) :
    carEnc q J Jp X .empty
        (fmul 1 (ws2 X' * ws2 X) (ws2 X) k
          (fkron (ws2 X') 1 (ws2 X) (ws2 X) s (fid (ws2 X)))) =
      fmul 1 (ws1 (carW X') * ws1 (carW X)) (ws1 (carW X))
        (carEnc q J Jp (.tensor X' X) .empty k)
        (fkron (ws1 (carW X')) 1 (ws1 (carW X)) (ws1 (carW X))
          (carEnc q J Jp .empty X' s) (fid (ws1 (carW X)))) := by
  have hX := boxed_legP hJpb X
  -- the encodings of `s` and of `k`
  have es : carEnc q J Jp .empty X' s = fmul (ws1 (carW X')) (ws2 X') 1 (legJ q J X') s := by
    show fmul (ws1 (carW X')) (ws2 X') 1 (legJ q J X') (fmul (ws2 X') 1 1 s (fid 1)) = _
    rw [fmul_fid_right hs]
  have ek : carEnc q J Jp (.tensor X' X) .empty k = fmul 1 (ws2 X' * ws2 X) (ws1 (carW X') * ws1 (carW X)) k
      (fkron (ws2 X') (ws1 (carW X')) (ws2 X) (ws1 (carW X)) (legP q Jp X') (legP q Jp X)) := by
    show fmul 1 1 (ws1 (carW X') * ws1 (carW X)) (fid 1) (fmul 1 (ws2 X' * ws2 X) (ws1 (carW X') * ws1 (carW X)) k
      (fkron (ws2 X') (ws1 (carW X')) (ws2 X) (ws1 (carW X)) (legP q Jp X') (legP q Jp X))) = _
    rw [fmul_fid_left (boxed_fmul _ _ _ _ _)]
  -- the left side: `k · (s ⊗ J⁺_X)`
  have kl := fmul_fkron (ws2 X') 1 1 (ws2 X) (ws2 X) (ws1 (carW X)) s (fid (ws2 X)) (fid 1) (legP q Jp X)
  rw [fkron_one_left hX, fmul_fid_right hs, fmul_fid_left hX, Nat.one_mul, Nat.one_mul] at kl
  have lhs : carEnc q J Jp X .empty
      (fmul 1 (ws2 X' * ws2 X) (ws2 X) k (fkron (ws2 X') 1 (ws2 X) (ws2 X) s (fid (ws2 X)))) =
      fmul 1 (ws2 X' * ws2 X) (ws1 (carW X)) k (fkron (ws2 X') 1 (ws2 X) (ws1 (carW X)) s (legP q Jp X)) := by
    show fmul 1 1 (ws1 (carW X)) (fid 1) (fmul 1 (ws2 X) (ws1 (carW X))
      (fmul 1 (ws2 X' * ws2 X) (ws2 X) k (fkron (ws2 X') 1 (ws2 X) (ws2 X) s (fid (ws2 X)))) (legP q Jp X)) = _
    rw [fmul_fid_left (boxed_fmul _ _ _ _ _), fmul_assoc, kl]
  -- the right side: `(k · J⁺) · (J s ⊗ 1)`
  have kr := fmul_fkron (ws2 X') (ws1 (carW X')) 1 (ws2 X) (ws1 (carW X)) (ws1 (carW X)) (legP q Jp X')
    (legP q Jp X) (fmul (ws1 (carW X')) (ws2 X') 1 (legJ q J X') s) (fid (ws1 (carW X)))
  rw [fmul_fid_right hX, ← fmul_assoc (ws2 X') (ws1 (carW X')) (ws2 X') 1, legP_legJ hpj X', fmul_fid_left hs,
    Nat.one_mul] at kr
  rw [lhs, ek, es, fmul_assoc, kr]

/-- The flat matrix of the effect `λ⁻¹ ; σ ▷ X ; k` of a state. -/
theorem toFM_effTerm {L : Type} {dim : L → ℕ} {X X' : Word L}
    (σ : 𝟙_ (Obj (fullOn L dim)) ⟶ real (letterOn L dim) X')
    (k : real (letterOn L dim) (.tensor X' X) ⟶ real (letterOn L dim) .empty) :
    toFM ((λ_ (real (letterOn L dim) X)).inv ≫ σ ▷ real (letterOn L dim) X ≫ k) =
      fmul 1 (wsD dim X' * wsD dim X) (wsD dim X) (toFM k)
        (fkron (wsD dim X') 1 (wsD dim X) (wsD dim X) (toFM σ) (fid (wsD dim X))) := by
  rw [toFM_comp, toFM_comp, toFM_whiskerRight, toFM_leftUnitor_inv]
  simp only [osize_real, osize_unit, osize_tensor, Nat.one_mul]
  exact fmul_fid_right (boxed_fmul _ _ _ _ _)

/-- **The encoding of a primitive state of the two sorts is a generated state of the carrier**, when the encodings
of the primitive states are primitive states. -/
theorem genL_carEnc_prim (hprim : ∀ W t, t ∈ primL2 W → carEnc q J Jp .empty W t ∈ primL1 (carW W))
    {X : Word (Bool ⊕ Empty)} {σ : 𝟙_ (Obj (fullOn (Bool ⊕ Empty) (sz2 q))) ⟶ R2 X}
    (hσ : σ ∈ primsOn (sz2 q) primL2 X) :
    GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) .empty (carW X) (carEnc q J Jp .empty X (toFM σ)) := by
  have hm := hprim X _ hσ
  have hb : Boxed (osize (real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X)))
      (osize (𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))))) (carEnc q J Jp .empty X (toFM σ)) := by
    rw [osize_real, osize_unit]; exact boxed_carEnc .empty X (toFM σ)
  have e : toFM (ofFMOn (carEnc q J Jp .empty X (toFM σ)) :
      𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X)) =
      carEnc q J Jp .empty X (toFM σ) := toFM_ofFMOn_of_boxed hb
  have hσ1 : (ofFMOn (carEnc q J Jp .empty X (toFM σ)) :
      𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))) ⟶ real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X)) ∈
        primsOn (sz1 q) primL1 (carW X) := by
    show toFM _ ∈ primL1 (carW X)
    rw [e]; exact hm
  exact ⟨_, GenS.prim hσ1, e⟩

/-- **Generated maps of the sweep of the two sorts are encoded in generated maps of the sweep of the carrier**
(Theorem 43.4 with the encodings of Theorem 43.4), when the encodings of the physical maps of the
two sorts are generated
maps of the carrier. -/
theorem genS_carEnc (hJpb : Boxed q (q * q) Jp) (hpj : fmul q (q * q) q Jp J = fid q)
    (hPh : ∀ {U V : Word (Bool ⊕ Empty)} (f : R2 U ⟶ R2 V), LPh (sz2 q) base2 f →
      GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (carW U) (carW V) (carEnc q J Jp U V (toFM f)))
    (hprim : ∀ W t, t ∈ primL2 W → carEnc q J Jp .empty W t ∈ primL1 (carW W))
    {X Y : Word (Bool ⊕ Empty)} {f : R2 X ⟶ R2 Y}
    (hf : GenS (LPh (sz2 q) base2) (primsOn (sz2 q) primL2) f) :
    GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (carW X) (carW Y) (carEnc q J Jp X Y (toFM f)) := by
  induction hf with
  | ph hg => exact hPh _ hg
  | prim hσ => exact genL_carEnc_prim hprim hσ
  | @eff X X' σ hσ k hk =>
    obtain ⟨f₁, hf₁, e₁⟩ : ∃ f₁ : 𝟙_ (Obj (fullOn (Unit ⊕ Empty) (sz1 q))) ⟶
        real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X'),
        GenS (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (X := .empty) (Y := carW X') f₁ ∧
          toFM f₁ = carEnc q J Jp .empty X' (toFM σ) := genL_carEnc_prim (base1 := base1) hprim hσ
    obtain ⟨f₂, hf₂, e₂⟩ : ∃ f₂ : real (letterOn (Unit ⊕ Empty) (sz1 q)) (.tensor (carW X') (carW X)) ⟶
        real (letterOn (Unit ⊕ Empty) (sz1 q)) .empty,
        GenS (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) f₂ ∧
          toFM f₂ = carEnc q J Jp (.tensor X' X) .empty (toFM k) := hPh k hk
    have hs : Boxed (ws2 X') 1 (toFM σ) := by
      have := boxed_toFM σ; rwa [osize_real, osize_unit] at this
    have hw : GenS (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (X := .tensor .empty (carW X))
        (Y := .tensor (carW X') (carW X)) (f₁ ▷ real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X)) := by
      have := GenS.tensor hf₁ (GenS.ph ((wordClosed_LPh base1).id (carW X)))
      rwa [tensorHom_id] at this
    have hfm : toFM ((λ_ (real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X))).inv ≫
        f₁ ▷ real (letterOn (Unit ⊕ Empty) (sz1 q)) (carW X) ≫ f₂) =
        carEnc q J Jp X .empty (toFM ((λ_ (R2 X)).inv ≫ σ ▷ R2 X ≫ k)) := by
      rw [toFM_effTerm (X := carW X) (X' := carW X') f₁ f₂, e₁, e₂, toFM_effTerm σ k]
      exact (carEnc_eff hJpb hpj hs).symm
    exact ⟨_, GenS.comp (GenS.ph ((wordClosed_LPh base1).leftUnitorInv (carW X))) (GenS.comp hw hf₂), hfm⟩
  | comp _ _ ih₁ ih₂ =>
    rw [toFM_comp, osize_real, osize_real, osize_real, carEnc_comp hpj]
    exact ih₁.comp ih₂
  | tensor _ _ ih₁ ih₂ =>
    rw [toFM_tensorHom, osize_real, osize_real, osize_real, osize_real]
    show GenL _ _ _ (.tensor _ _) (.tensor _ _) (carEnc q J Jp (.tensor _ _) (.tensor _ _) _)
    rw [carEnc_tensor]
    exact ih₁.tensor ih₂
  | add _ _ ih₁ ih₂ => rw [toFM_add, carEnc_add]; exact ih₁.add ih₂
  | smul a _ ih => rw [toFM_smul, carEnc_smul]; exact ih.smul a

/-- **Literal expressions of the two sorts are encoded in generated maps of the sweep of the carrier, and so are
their adjoints** (Theorem 43.4 with the encodings of Theorem 43.4): over a base of the two sorts
closed under adjoints whose
encodings are generated, and a base of the carrier containing `J J⁺`. -/
theorem genL_carEnc (hJ : Boxed (q * q) q J) (hJpb : Boxed q (q * q) Jp) (hv : v ≠ 0)
    (hJp : Jp = (v : ℂ) • fadj (q * q) q J) (hpj : fmul q (q * q) q Jp J = fid q)
    (hbox1 : ∀ X Y t, base1 X Y t → Boxed (ws1 Y) (ws1 X) t)
    (hbox2 : ∀ X Y t, base2 X Y t → Boxed (ws2 Y) (ws2 X) t)
    (hsym : ∀ X Y t, base2 X Y t → base2 Y X (fadj (ws2 Y) (ws2 X) t))
    (hbase : ∀ X Y t, base2 X Y t →
      GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (carW X) (carW Y) (carEnc q J Jp X Y t))
    (hP : LitGen (sz1 q) base1 (carW (.letter (.inl true))) (carW (.letter (.inl true)))
      (fmul (q * q) q (q * q) J Jp))
    {X Y : Word (Bool ⊕ Empty)} {t : FM} (ht : LitGen (sz2 q) base2 X Y t) :
    GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (carW X) (carW Y) (carEnc q J Jp X Y t) ∧
      GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (carW Y) (carW X)
        (carEnc q J Jp Y X (fadj (ws2 Y) (ws2 X) t)) := by
  have free : ∀ {X Y : Word (Bool ⊕ Empty)} {t : FM}, LitGen (sz2 q) (fun _ _ _ => False) X Y t →
      GenL (sz1 q) (LPh (sz1 q) base1) (primsOn (sz1 q) primL1) (carW X) (carW Y) (carEnc q J Jp X Y t) :=
    fun h => genL_of_ph base1 primL1 hbox1
      (litGen_carEnc (base2 := fun _ _ _ => False) hJ hJpb hv hJp hpj (fun _ _ _ h => h.elim) hP h)
  induction ht with
  | base h => exact ⟨hbase _ _ _ h, hbase _ _ _ (hsym _ _ _ h)⟩
  | id X => exact ⟨free (LitGen.id X), free (LitGen.id X).adjoint⟩
  | @comp X Y Z t s _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [carEnc_comp hpj]; exact ih₁.1.comp ih₂.1
    · rw [fadj_fmul, carEnc_comp hpj]; exact ih₂.2.comp ih₁.2
  | @tensor X Y X' Y' t s _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [carEnc_tensor]; exact ih₁.1.tensor ih₂.1
    · show GenL _ _ _ (.tensor _ _) (.tensor _ _)
        (carEnc q J Jp (.tensor Y Y') (.tensor X X') (fadj (ws2 Y * ws2 Y') (ws2 X * ws2 X') _))
      rw [fadj_fkron, carEnc_tensor]; exact ih₁.2.tensor ih₂.2
  | adjoint h ih =>
    refine ⟨ih.2, ?_⟩
    rw [fadj_fadj (litGen_boxed hbox2 h)]; exact ih.1
  | zero X Y => exact ⟨free (LitGen.zero X Y), by rw [fadj_zero]; exact free (LitGen.zero Y X)⟩
  | add _ _ ih₁ ih₂ =>
    refine ⟨?_, ?_⟩
    · rw [carEnc_add]; exact ih₁.1.add ih₂.1
    · rw [fadj_add, carEnc_add]; exact ih₁.2.add ih₂.2
  | smul a _ ih =>
    refine ⟨?_, ?_⟩
    · rw [carEnc_smul]; exact ih.1.smul a
    · rw [fadj_smul, carEnc_smul]; exact ih.2.smul _
  | assoc X Y Z => exact ⟨free (LitGen.assoc X Y Z), free (LitGen.assoc X Y Z).adjoint⟩
  | lunitor X => exact ⟨free (LitGen.lunitor X), free (LitGen.lunitor X).adjoint⟩
  | runitor X => exact ⟨free (LitGen.runitor X), free (LitGen.runitor X).adjoint⟩

end Encode

end SymPlGH.Decision.Compile.Bal.OrdPal
