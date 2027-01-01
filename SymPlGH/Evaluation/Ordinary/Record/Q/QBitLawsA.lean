module

public import SymPlGH.Evaluation.Ordinary.FibreWordAct
public import SymPlGH.Evaluation.Ordinary.Record.Q.QRoleBitLaws
public import SymPlGH.Evaluation.Ordinary.Record.Cut.CutUnitLawsCup
public import SymPlGH.Evaluation.Ordinary.Record.Strands.EdgeKeyedPar

/-!
# The bit laws of the copy, the split, the cup, the counit and the root

For type Q the same calculation is first done on the even matrix units, left and right multiplication by the two
odd generators being commuting odd involutions; the balanced actions and their associativity
(Lemmas 17.16, 17.20 and 17.27).

On a word of letters the left actions of the strand on the letters act on the word through its head letter
(`headActW`) and the right actions through its last letter (`tailActW`). A coupon map that is a map of left modules for
these actions between its input and its output word (`QHeadNat`) commutes on the fibre with the left multiplications
by the odd generator at the heads of its words, and one that is a map of right modules (`QTailNat`) with the right
multiplications at their last positions (`head_comm`, `tail_comm`). The copy, the split and the cup carry the left
generator of their input to their first output and the right generator to their last output in this way
(`bit_copy_left` … `bit_cup_right`). A word of one letter at equal labels sees only the block of its letter there
(`shapeAt_single_diag`), so a map from such a word to the empty word that sees only the range of a family `Pn` sees the
left and the right generator alike when they agree after `Pn` at equal labels, and so does a map to such a word with
image in that range: the counit and the root, which see only the neutral fibre, the range of the reader of the unit
grade (`bit_counit`, `bit_root`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Ordinary

open SymPlGH.Decision.Spaces Word OrderedCoordinateMatrix Matrix
open SymPlGH.Evaluation.Ordinary.TypedRecord
open scoped Kronecker

namespace RegularFermionFibre

/-- **A word of one letter at equal labels sees only the block of its letter there**, when the empty word has no
vectors at distinct labels. -/
theorem shapeAt_single_diag_of {L' : Type} {F' : Alphabet L'} {Lab : Type} [Fintype Lab] [DecidableEq Lab]
    {ln nt es : L' → Prop} {rd : ∀ W : Word L', Set (Mat F'.dim W W)} (Φ : LabelledSuperFibre F' Lab ln nt es rd)
    {n : ℕ} (σ : Fin n → L')
    (H H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (Φ.Idx (.letter (σ x)) a b) (Φ.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (a : Lab) (h : H x a a = H' x a a)
    (hz : ∀ b, b ≠ a → ∀ w : Φ.Idx (ofList σ []) b a → ℂ, w = 0) :
    shapeAt Φ σ H [x] 0 a a = shapeAt Φ σ H' [x] 0 a a := by
  refine matrix_ext_joined Φ _ _ fun b v p => ?_
  rw [shapeAt_cons_zero_mulVec Φ σ H x [] a a b v p, shapeAt_cons_zero_mulVec Φ σ H' x [] a a b v p]
  by_cases hb : b = a
  · subst hb
    rw [h]
  · rw [hz b hb p, relTensorVec_zero_right, relTensorVec_zero_right]

end RegularFermionFibre

namespace RegularFibre

variable {L : Type} {F : Alphabet L} {Lab : Type} [Fintype Lab] [DecidableEq Lab] (R : RegularFibre F Lab)
  {n : ℕ} (σ : Fin n → L)

/-- **The left action on a word through its head letter**; zero on the empty word. -/
def headActW {N : Word L} (act : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x))) :
    ∀ U : List (Fin n), F.homSpan (.tensor N (ofList σ U)) (ofList σ U)
  | [] => 0
  | x :: U => headAct (act x) (ofList σ U)

/-- **The right action on a word through its last letter**; zero on the empty word. -/
def tailActW {N : Word L} (act : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) :
    ∀ U : List (Fin n), F.homSpan (.tensor (ofList σ U) N) (ofList σ U)
  | [] => 0
  | [x] => tailOne (act x)
  | y :: x :: U => tailCons (.letter (σ y)) (tailActW act (x :: U))

/-- The tail action of a word ending in `x` is the tail action of `x` on the rest. -/
theorem tailActW_append {N : Word L} (act : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x))) :
    ∀ (U : List (Fin n)) (x : Fin n), tailActW σ act (U ++ [x]) = tailAct σ x (act x) U
  | [], _ => rfl
  | [_], _ => rfl
  | y :: z :: U, x => by
    show tailCons (.letter (σ y)) (tailActW σ act ((z :: U) ++ [x])) =
      tailCons (.letter (σ y)) (tailAct σ x (act x) (z :: U))
    rw [tailActW_append act (z :: U) x]

variable {line neutral evenSort : L → Prop} {reader : ∀ W : Word L, Set (Mat F.dim W W)}
  (Pp : PlainPalette R line neutral evenSort reader)
  (H : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)

/-- **A map of left modules commutes with the left multiplications at the heads of its words.** -/
theorem head_comm {N : Word L} (act : ∀ x : Fin n, F.homSpan (.tensor N (.letter (σ x))) (.letter (σ x)))
    (u : ∀ a, R.Idx N a a → ℂ) {U W : List (Fin n)} (g : F.homSpan (ofList σ U) (ofList σ W))
    (hg : g.1 * (headActW σ act U).1 = (headActW σ act W).1 * ((1 : Mat F.dim N N) ⊗ₖ g.1))
    (x y : Fin n) (U' W' : List (Fin n)) (hU : U = x :: U') (hW : W = y :: W')
    (hx : ∀ a b, H x a b = R.leftMulMat (act x) (u a) b) (hy : ∀ a b, H y a b = R.leftMulMat (act y) (u a) b)
    (a c : Lab) :
    shapeAt Pp.fibre σ H W 0 a c * R.map g a c = R.map g a c * shapeAt Pp.fibre σ H U 0 a c := by
  subst hU hW
  rw [R.shapeAt_head Pp σ H x U' (act x) u hx, R.shapeAt_head Pp σ H y W' (act y) u hy]
  exact R.map_leftMulMat _ _ g hg (u a) c

/-- **A map of right modules commutes with the right multiplications at the last positions of its words.** -/
theorem tail_comm {N : Word L} (act : ∀ x : Fin n, F.homSpan (.tensor (.letter (σ x)) N) (.letter (σ x)))
    (u : ∀ a, R.Idx N a a → ℂ) {U W : List (Fin n)} (g : F.homSpan (ofList σ U) (ofList σ W))
    (hg : g.1 * (tailActW σ act U).1 = (tailActW σ act W).1 * (g.1 ⊗ₖ (1 : Mat F.dim N N)))
    (x y : Fin n) (U' W' : List (Fin n)) (hU : U = U' ++ [x]) (hW : W = W' ++ [y])
    (hx : ∀ a b, H x a b = R.rightMulMat (act x) (u b) a) (hy : ∀ a b, H y a b = R.rightMulMat (act y) (u b) a)
    (a c : Lab) :
    shapeAt Pp.fibre σ H W W'.length a c * R.map g a c = R.map g a c * shapeAt Pp.fibre σ H U U'.length a c := by
  subst hU hW
  rw [tailActW_append, tailActW_append] at hg
  rw [R.shapeAt_tail Pp σ H x (act x) u hx U' a c, R.shapeAt_tail Pp σ H y (act y) u hy W' a c]
  exact R.map_rightMulMat _ _ g hg (u c) a

/-- **A word of one letter at equal labels sees only the block of its letter there.** -/
theorem shapeAt_single_diag
    (H' : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    (x : Fin n) (a : Lab) (h : H x a a = H' x a a) :
    shapeAt Pp.fibre σ H [x] 0 a a = shapeAt Pp.fibre σ H' [x] 0 a a :=
  RegularFermionFibre.shapeAt_single_diag_of Pp.fibre σ H H' x a h fun _ hb w => R.unit_vec_zero hb w

/-- **A map from a word of one letter to the empty word sees two operators on the letter alike** when it sees only the
range of a family `Pn` and the two agree after `Pn` at equal labels. -/
theorem counit_diag
    (H' Pn : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    {U W : List (Fin n)} (x : Fin n) (hU : U = [x]) (hW : W = []) (hH : ∀ a, Pn x a a * H x a a = Pn x a a * H' x a a)
    (a c : Lab) (G : Matrix (R.Idx (ofList σ W) a c) (R.Idx (ofList σ U) a c) ℂ)
    (hG : G * shapeAt Pp.fibre σ Pn U 0 a c = G) :
    G * shapeAt Pp.fibre σ H U 0 a c = G * shapeAt Pp.fibre σ H' U 0 a c := by
  subst hU hW
  by_cases hac : a = c
  · subst hac
    rw [← hG, Matrix.mul_assoc, Matrix.mul_assoc, shapeAt_mul, shapeAt_mul,
      R.shapeAt_single_diag σ Pp (fun x a b => Pn x a b * H x a b) (fun x a b => Pn x a b * H' x a b) x a (hH a)]
  · have : IsEmpty (R.Idx .empty a c) := Fintype.card_eq_zero_iff.mp (by rw [R.unit_dim]; simp [hac])
    ext i
    exact isEmptyElim i

/-- **A map from the empty word to a word of one letter is seen alike by two operators on the letter** when its image
lies in the range of a family `Pn` and the two agree before `Pn` at equal labels. -/
theorem root_diag
    (H' Pn : ∀ x : Fin n, ∀ a b : Lab, Matrix (R.Idx (.letter (σ x)) a b) (R.Idx (.letter (σ x)) a b) ℂ)
    {U W : List (Fin n)} (x : Fin n) (hU : U = []) (hW : W = [x]) (hH : ∀ a, H x a a * Pn x a a = H' x a a * Pn x a a)
    (a c : Lab) (G : Matrix (R.Idx (ofList σ W) a c) (R.Idx (ofList σ U) a c) ℂ)
    (hG : shapeAt Pp.fibre σ Pn W 0 a c * G = G) :
    shapeAt Pp.fibre σ H W 0 a c * G = shapeAt Pp.fibre σ H' W 0 a c * G := by
  subst hU hW
  by_cases hac : a = c
  · subst hac
    rw [← hG, ← Matrix.mul_assoc, ← Matrix.mul_assoc, shapeAt_mul, shapeAt_mul,
      R.shapeAt_single_diag σ Pp (fun x a b => H x a b * Pn x a b) (fun x a b => H' x a b * Pn x a b) x a (hH a)]
  · have : IsEmpty (R.Idx .empty a c) := Fintype.card_eq_zero_iff.mp (by rw [R.unit_dim]; simp [hac])
    ext _ j
    exact isEmptyElim j

end RegularFibre

end SymPlGH.Evaluation.Ordinary

namespace SymPlGH.Evaluation.Ordinary.TypedRecord

open SymPlGH.Evaluation.Parity SymPlGH.Evaluation.Structural SymPlGH.Decision.Spaces Word
open SymPlGH.Evaluation.Odd.Record SymPlGH.Evaluation.Ordinary SymPlGH.Geometry LabelProp Strand CodeLegs
open PlanarCounting.Statement SymPlGH.GHStatement
open SymPlGH.Evaluation.Ordinary.Palette (PLetter RoleParity)
open Matrix
open scoped Kronecker

namespace Ribbon

attribute [local instance] physChargeComm physChargeFintype physChargeDecEq physBlockFintype

variable {q : ℕ} {P : Presentation q}
  {Lf : SymPlGH.Assembly.OrdinaryLift fun x y => P.field.complexEmbedding (Matrix.of P.interaction.table x y)}
  {hdiag : ∀ a, Lf.core a a = 1} {scale : Lf.scale = 1}
  {frt : SymPlGH.FiniteType.OrdinaryFRT (Matrix.of P.interaction.table)}
  {r₀ : ℕ} {hr₀ : Odd r₀} {hrh₀ : r₀ < Lf.period} {hW₀ : ∃ a, liftMoment Lf a r₀ ≠ 0} [NeZero Lf.period]
  {pd : CutPalData Lf hdiag scale frt hr₀ hrh₀ hW₀} (T : PhysTagsC Lf hdiag scale frt hr₀ hrh₀ hW₀)
  {J₀ : Type} [Fintype J₀] [DecidableEq J₀] {line neutral evenSort : PLetter Lf.period → Prop}
  {reader : ∀ W : Word (PLetter Lf.period), Set (Mat (cutPalB pd).dim W W)} {Rg : RegularFibre (cutPalB pd) J₀}
  (Pp : PlainPalette Rg line neutral evenSort reader)
  (carrier : PLetter Lf.period → Prop) [DecidablePred carrier]
  (actL : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter qStrandL) (.letter y)) (.letter y))
  (actR : ∀ y : PLetter Lf.period, (cutPalB pd).homSpan (.tensor (.letter y) (.letter qStrandL)) (.letter y))
  (u : ∀ a : J₀, Rg.Idx (.letter qStrandL) a a → ℂ)

/-- The coupon map at refined tags of a role as a generated map. -/
abbrev cutCoupon {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) :
    (cutPalB pd).homSpan (ofList (someL (physLetterT T R)) (cutSigIn T R k))
      (ofList (someL (physLetterT T R)) (cutSigOut T R k)) :=
  ⟨gRZ T R pd.Z ((physRoles T R).coupon k) h, (gRZ_rRealB pd T R _ h).mem⟩

/-- **The coupon map of a role is a map of left modules** for the left actions `actL` of the strand on the heads of its
words. -/
def QHeadNat {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) : Prop :=
  (cutCoupon T R k h).1 * (RegularFibre.headActW (someL (physLetterT T R))
      (fun x => actL (someL (physLetterT T R) x)) (cutSigIn T R k)).1 =
    (RegularFibre.headActW (someL (physLetterT T R)) (fun x => actL (someL (physLetterT T R) x))
      (cutSigOut T R k)).1 * ((1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)) ⊗ₖ (cutCoupon T R k h).1)

/-- **The coupon map of a role is a map of right modules** for the right actions `actR` of the strand on the last
letters of its words. -/
def QTailNat {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (k : CompiledRole Lf.period (PhysBlock Lf hdiag scale frt hr₀ hrh₀ hW₀))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon k))) : Prop :=
  (cutCoupon T R k h).1 * (RegularFibre.tailActW (someL (physLetterT T R))
      (fun x => actR (someL (physLetterT T R) x)) (cutSigIn T R k)).1 =
    (RegularFibre.tailActW (someL (physLetterT T R)) (fun x => actR (someL (physLetterT T R) x))
      (cutSigOut T R k)).1 * ((cutCoupon T R k h).1 ⊗ₖ (1 : Mat (cutPalB pd).dim (.letter qStrandL) (.letter qStrandL)))

variable {T carrier actL actR u}

/-- The left odd generator at a carrier letter is the left multiplication by the odd unit. -/
theorem oddGenL_carrier {y : PLetter Lf.period} (hy : carrier y) {i : Unit} {p q : Fin 1} (a b : J₀) :
    oddGenL (Rg := Rg) carrier actL u y i p q a b = Rg.leftMulMat (actL y) (u a) b := by
  simp [oddGenL, hy]

/-- The right odd generator at a carrier letter is the right multiplication by the odd unit. -/
theorem oddGenR_carrier {y : PLetter Lf.period} (hy : carrier y) {i : Unit} {p q : Fin 1} (a b : J₀) :
    oddGenR (Rg := Rg) carrier actR u y i p q a b = Rg.rightMulMat (actR y) (u b) a := by
  simp [oddGenR, hy]

section Laws

variable (hcA : carrier (cutL .even)) (hcX : ∀ o, carrier (cutL (.odd o)))
include hcA hcX

/-- **The copy carries the left generator of its input to its first output.** -/
theorem bit_copy_left (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h,
      QHeadNat T actL R .copy h) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) (a c : J₀) :
    cutShape T R Pp (oddGenL carrier actL u) (cutSigOut T R .copy) 0 () 0 0 a c * cutRoleF T R Pp .copy h a c =
      cutRoleF T R Pp .copy h a c * cutShape T R Pp (oddGenL carrier actL u) (cutSigIn T R .copy) 0 () 0 0 a c :=
  RegularFibre.head_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actL (someL (physLetterT T R) x)) u
    (cutCoupon T R .copy h) (hL R h) _ _ _ _ (cutSigIn_copy T R) (cutSigOut_copy T R) (oddGenL_carrier hcA)
    (oddGenL_carrier hcA) a c

/-- **The copy carries the right generator of its input to its second output.** -/
theorem bit_copy_right (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) h,
      QTailNat T actR R .copy h) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .copy))) (a c : J₀) :
    cutShape T R Pp (oddGenR carrier actR u) (cutSigOut T R .copy) 1 () 0 0 a c * cutRoleF T R Pp .copy h a c =
      cutRoleF T R Pp .copy h a c * cutShape T R Pp (oddGenR carrier actR u) (cutSigIn T R .copy) 0 () 0 0 a c :=
  RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x)) u
    (cutCoupon T R .copy h) (hR R h) _ _ [] [(physRoles T R).letter .even] (cutSigIn_copy T R) (cutSigOut_copy T R)
    (oddGenR_carrier hcA) (oddGenR_carrier hcA) a c

/-- **The split carries the left generator of its odd input to its odd output.** -/
theorem bit_split_left (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QHeadNat T actL R (.split o) h) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) (a c : J₀) :
    cutShape T R Pp (oddGenL carrier actL u) (cutSigOut T R (.split o)) 0 () 0 0 a c *
        cutRoleF T R Pp (.split o) h a c =
      cutRoleF T R Pp (.split o) h a c *
        cutShape T R Pp (oddGenL carrier actL u) (cutSigIn T R (.split o)) 0 () 0 0 a c :=
  RegularFibre.head_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actL (someL (physLetterT T R) x)) u
    (cutCoupon T R (.split o) h) (hL R o h) _ _ _ _ (cutSigIn_split T R o) (cutSigOut_split T R o)
    (oddGenL_carrier (hcX o)) (oddGenL_carrier (hcX o)) a c

/-- **The split carries the right generator of its odd input to its output `A`.** -/
theorem bit_split_right (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QTailNat T actR R (.split o) h) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.split o)))) (a c : J₀) :
    cutShape T R Pp (oddGenR carrier actR u) (cutSigOut T R (.split o)) 1 () 0 0 a c *
        cutRoleF T R Pp (.split o) h a c =
      cutRoleF T R Pp (.split o) h a c *
        cutShape T R Pp (oddGenR carrier actR u) (cutSigIn T R (.split o)) 0 () 0 0 a c :=
  RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x)) u
    (cutCoupon T R (.split o) h) (hR R o h) _ _ [] [(physRoles T R).letter (.odd o)] (cutSigIn_split T R o)
    (cutSigOut_split T R o) (oddGenR_carrier (hcX o)) (oddGenR_carrier hcA) a c

/-- **The cup carries the left generator of `A` to its first output.** -/
theorem bit_cup_left (hL : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QHeadNat T actL R (.cup o) h) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) (a c : J₀) :
    cutShape T R Pp (oddGenL carrier actL u) (cutSigOut T R (.cup o)) 0 () 0 0 a c *
        cutRoleF T R Pp (.cup o) h a c =
      cutRoleF T R Pp (.cup o) h a c *
        cutShape T R Pp (oddGenL carrier actL u) (cutSigIn T R (.cup o)) 0 () 0 0 a c :=
  RegularFibre.head_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actL (someL (physLetterT T R) x)) u
    (cutCoupon T R (.cup o) h) (hL R o h) _ _ _ _ (cutSigIn_cup T R o) (cutSigOut_cup T R o)
    (oddGenL_carrier hcA) (oddGenL_carrier (hcX o)) a c

/-- **The cup carries the right generator of `A` to its second output.** -/
theorem bit_cup_right (hR : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) o h,
      QTailNat T actR R (.cup o) h) {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra)) (o : Bool)
    (h : RoleParity (physRoleOf T R ((physRoles T R).coupon (.cup o)))) (a c : J₀) :
    cutShape T R Pp (oddGenR carrier actR u) (cutSigOut T R (.cup o)) 1 () 0 0 a c *
        cutRoleF T R Pp (.cup o) h a c =
      cutRoleF T R Pp (.cup o) h a c *
        cutShape T R Pp (oddGenR carrier actR u) (cutSigIn T R (.cup o)) 0 () 0 0 a c :=
  RegularFibre.tail_comm Rg (someL (physLetterT T R)) Pp _ (fun x => actR (someL (physLetterT T R) x)) u
    (cutCoupon T R (.cup o) h) (hR R o h) _ _ [] [(physRoles T R).letter (.odd o)] (cutSigIn_cup T R o)
    (cutSigOut_cup T R o) (oddGenR_carrier hcA) (oddGenR_carrier (hcX (!o))) a c

variable (Pn : ∀ y : PLetter Lf.period, ∀ a b : J₀, Matrix (Rg.Idx (.letter y) a b) (Rg.Idx (.letter y) a b) ℂ)

/-- **The counit sees the left and the right generator alike** (`hmCounit` at the odd generator), when it sees only
the range of `Pn` and they agree after `Pn` on the strand at equal labels. -/
theorem bit_counit
    (hcen : ∀ a, Pn (cutL .even) a a * Rg.leftMulMat (actL (cutL .even)) (u a) a =
      Pn (cutL .even) a a * Rg.rightMulMat (actR (cutL .even)) (u a) a)
    (hco : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .counit))) (a c : J₀),
      cutRoleF T R Pp .counit h a c *
          shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x))
            (cutSigIn T R .counit) 0 a c = cutRoleF T R Pp .counit h a c) :
    UnitLawCounit T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R h i p q a c
  exact RegularFibre.counit_diag Rg (someL (physLetterT T R)) Pp
    (fun x a b => oddGenL carrier actL u (someL (physLetterT T R) x) i p q a b)
    (fun x a b => oddGenR carrier actR u (someL (physLetterT T R) x) i p q a b)
    (fun x => Pn (someL (physLetterT T R) x)) ((physRoles T R).letter .even)
    (cutSigIn_counit T R) (cutSigOut_counit T R)
    (fun a => by
      have hcA' : carrier (someL (physLetterT T R) ((physRoles T R).letter .even)) := hcA
      rw [oddGenL_carrier hcA' a a, oddGenR_carrier hcA' a a]
      exact hcen a) a c _ (hco R h a c)

/-- **The root emits the left and the right generator alike** (`hmRoot` at the odd generator), when its image lies
in the range of `Pn` and they agree before `Pn` on the strand at equal labels. -/
theorem bit_root
    (hcen : ∀ a, Rg.leftMulMat (actL (cutL .even)) (u a) a * Pn (cutL .even) a a =
      Rg.rightMulMat (actR (cutL .even)) (u a) a * Pn (cutL .even) a a)
    (hro : ∀ {extra : Finset ℂ} (R : PhysRecordField P (physCover T extra))
      (h : RoleParity (physRoleOf T R ((physRoles T R).coupon .root))) (a c : J₀),
      shapeAt Pp.fibre (someL (physLetterT T R)) (fun x => Pn (someL (physLetterT T R) x))
          (cutSigOut T R .root) 0 a c * cutRoleF T R Pp .root h a c = cutRoleF T R Pp .root h a c) :
    UnitLawRoot T Pp (oddGenL carrier actL u) (oddGenR carrier actR u) := by
  intro extra R h i p q a c
  exact RegularFibre.root_diag Rg (someL (physLetterT T R)) Pp
    (fun x a b => oddGenL carrier actL u (someL (physLetterT T R) x) i p q a b)
    (fun x a b => oddGenR carrier actR u (someL (physLetterT T R) x) i p q a b)
    (fun x => Pn (someL (physLetterT T R) x)) ((physRoles T R).letter .even)
    (cutSigIn_root T R) (cutSigOut_root T R)
    (fun a => by
      have hcA' : carrier (someL (physLetterT T R) ((physRoles T R).letter .even)) := hcA
      rw [oddGenL_carrier hcA' a a, oddGenR_carrier hcA' a a]
      exact hcen a) a c _ (hro R h a c)

end Laws

end Ribbon

end SymPlGH.Evaluation.Ordinary.TypedRecord
