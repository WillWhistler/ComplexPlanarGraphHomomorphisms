module

public import SymPlGH.Paper.Section14PlusCrossDualWord
public import SymPlGH.Paper.Section14WrapCrossChiWordExpand
public import SymPlGH.Paper.Section14PlusCrossDualDrop

/-!
# The dual colour passing a whole word carries the readers of the word (Lemma 14.51)

In the proof of Lemma 14.51 (Rule 2) the crossings of a wrapped string `Y` with the colour wires of the port respect the
numbered parts number by number. The colour passing `Y` from its right carries the readers of the letters of `Y` from
their places before the colour to their places after it, letter by letter; bent along the cup and the cap of the colour,
the dual colour passing `Y` from its left carries them from their places after the dual colour to their places before
it.

* `squareProp_tensor`, `squareProp_comp`: readers pass the tensor rule and composition, layer by layer.
* `squareProp_crossDualXW`: **the dual colour passing a word carries the readers of the word** when the colour passing
  the word does.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

/-- **Optional positions of a concatenation by length**: the first `m` positions from `p`, the rest from `p'`. -/
def appPos (m : ℕ) (p p' : ℕ → Option ℕ) (k : ℕ) : Option ℕ := if k < m then p k else p' (k - m)

section Layers

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- The optional positions of a concatenation depend only on the length of the first word. -/
theorem appendPosO_eq_appPos (u : List (Fin R.letters)) (p p' : ℕ → Option ℕ) :
    R.appendPosO u p p' = appPos u.length p p' := rfl

/-- **The label at the root is one** at every consistent label. -/
def TopOne {u v : List (Fin R.letters)} (e : Expr R.signature u v) : Prop :=
  ∀ ℓ, R.ConsistentNode laws e ℓ → R.topLabel e ℓ = 1

theorem topOne_id (w : List (Fin R.letters)) : TopOne laws (Expr.id (S := R.signature) w) := fun _ hc => hc

theorem topOne_coupon (k : Fin R.signature.coupons) (hk : R.NaturalCoupon laws k) :
    TopOne laws (Expr.coupon (S := R.signature) k) := fun _ hc => hc hk

theorem topOne_comp {u v w : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature v w}
    (hf : TopOne laws f) (hg : TopOne laws g) : TopOne laws (Expr.comp f g) := fun ℓ hc => by
  change ℓ.1 = 1
  rw [hc.2.2, hf _ hc.1, hg _ hc.2.1, one_mul]

theorem topOne_tensor {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    (hf : TopOne laws f) (hg : TopOne laws g) : TopOne laws (Expr.tensor f g) := fun ℓ hc => by
  change ℓ.1 = 1
  rw [hc.2.2, hf _ hc.1, hg _ hc.2.1, one_mul]

theorem topOne_castSource {u u' v : List (Fin R.letters)} (h : u = u') {e : Expr R.signature u v}
    (he : TopOne laws e) : TopOne laws (castSource h e) := by
  subst h; exact he

theorem topOne_castTarget {u v v' : List (Fin R.letters)} (h : v = v') {e : Expr R.signature u v}
    (he : TopOne laws e) : TopOne laws (castTarget h e) := by
  subst h; exact he

/-- **An expression whose coupons pass the reference, with no reader, has the label one at its root.** -/
theorem topOne_of_plainPass : ∀ {u v : List (Fin R.letters)} (e : Expr R.signature u v), Expr.PlainPass R e →
    TopOne laws e
  | _, _, .coupon k, hp => topOne_coupon laws k (naturalCoupon_of_passes laws k hp)
  | _, _, .id w, _ => topOne_id laws w
  | _, _, .read _, hp => hp.elim
  | _, _, .comp f g, hp => topOne_comp laws (topOne_of_plainPass f hp.1) (topOne_of_plainPass g hp.2)
  | _, _, .tensor f g, hp => topOne_tensor laws (topOne_of_plainPass f hp.1) (topOne_of_plainPass g hp.2)

/-- Readers pass a composite layer by layer. -/
theorem squareProp_comp {u v w : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature v w}
    {p q r : ℕ → Option ℕ} (hf : SquareProp R laws p q u v f) (hg : SquareProp R laws q r v w g) :
    SquareProp R laws p r u w (Expr.comp f g) := fun ℓ hc => by
  rw [R.unitOf_comp laws f g ℓ hc, Matrix.mul_assoc, hf _ hc.1, ← Matrix.mul_assoc, hg _ hc.2.1, Matrix.mul_assoc]

/-- Readers at positions agreeing below the lengths of the words are carried alike. -/
theorem squareProp_congr {u v : List (Fin R.letters)} {e : Expr R.signature u v} {p q p' q' : ℕ → Option ℕ}
    (hp : ∀ k < u.length, p k = p' k) (hq : ∀ k < v.length, q k = q' k) (h : SquareProp R laws p q u v e) :
    SquareProp R laws p' q' u v e := fun ℓ hc => by
  rw [← R.selAtO_congr laws u p p' hp, ← R.selAtO_congr laws v q q' hq]
  exact h ℓ hc

/-- Every map carries the empty readers. -/
theorem squareProp_none {u v : List (Fin R.letters)} (e : Expr R.signature u v) :
    SquareProp R laws (fun _ => none) (fun _ => none) u v e := fun ℓ _ => by
  rw [R.selAtO_none laws, R.selAtO_none laws, Matrix.mul_one, Matrix.one_mul]

/-- **An expression of identities carries the readers at their places.** -/
theorem squareProp_idOnly {u v : List (Fin R.letters)} (e : Expr R.signature u v) (he : Expr.IdOnly e)
    {p q : ℕ → Option ℕ} (hpq : ∀ k < u.length, p k = q k) : SquareProp R laws p q u v e := fun ℓ hc => by
  have ew := Expr.IdOnly.eq e he
  subst ew
  rw [eq_of_heq (unitOf_idOnly laws e he ℓ hc), Matrix.one_mul, Matrix.mul_one]
  exact R.selAtO_congr laws _ p q hpq

theorem squareProp_id (w : List (Fin R.letters)) (p : ℕ → Option ℕ) :
    SquareProp R laws p p w w (Expr.id (S := R.signature) w) :=
  squareProp_idOnly laws (Expr.id (S := R.signature) w) trivial fun _ _ => rfl

theorem squareProp_castSource {u u' v : List (Fin R.letters)} (h : u = u') {e : Expr R.signature u v}
    {p q : ℕ → Option ℕ} (he : SquareProp R laws p q u v e) : SquareProp R laws p q u' v (castSource h e) := by
  subst h; exact he

theorem squareProp_castTarget {u v v' : List (Fin R.letters)} (h : v = v') {e : Expr R.signature u v}
    {p q : ℕ → Option ℕ} (he : SquareProp R laws p q u v e) : SquareProp R laws p q u v' (castTarget h e) := by
  subst h; exact he

theorem squareProp_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') {e : Expr R.signature u v}
    {p q : ℕ → Option ℕ} (he : SquareProp R laws p q u v e) :
    SquareProp R laws p q u' v' (Bend.castExpr hu hv e) := by
  subst hu hv; exact he

/-- **Readers pass the tensor rule** (Lemma 14.34): when the second map has the label one at its root, squares of the
two maps give a square of their tensor product at the concatenated positions. -/
theorem squareProp_tensor {u v u' v' : List (Fin R.letters)} {f : Expr R.signature u v} {g : Expr R.signature u' v'}
    {p q p' q' : ℕ → Option ℕ} (hf : SquareProp R laws p q u v f) (hg : SquareProp R laws p' q' u' v' g)
    (htop : TopOne laws g) :
    SquareProp R laws (R.appendPosO u p p') (R.appendPosO v q q') (u ++ u') (v ++ v') (Expr.tensor f g) :=
  fun ℓ hc => R.unitOf_tensor_square laws f g ℓ hc (htop _ hc.2.1) (hf _ hc.1) (hg _ hc.2.1)

/-- A map beside the empty identity on its left carries the readers it carries. -/
theorem squareProp_tensor_idNil_left {u v : List (Fin R.letters)} {g : Expr R.signature u v} {p q : ℕ → Option ℕ}
    (hg : SquareProp R laws p q u v g) : SquareProp R laws p q u v (Expr.tensor (Expr.id []) g) := fun ℓ hc => by
  rw [unitOf_tensor_idNil_left laws g ℓ hc]
  exact hg _ hc.2.1

/-- A map followed by identities carries the readers it carries. -/
theorem squareProp_comp_idOnly_right {u v w : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature v w} (hg : Expr.IdOnly g) {p q : ℕ → Option ℕ} (hf : SquareProp R laws p q u v f) :
    SquareProp R laws p q u w (Expr.comp f g) :=
  squareProp_comp laws hf (squareProp_idOnly laws g hg fun _ _ => rfl)

/-- Identities followed by a map carry the readers the map carries. -/
theorem squareProp_comp_idOnly_left {u v w : List (Fin R.letters)} {f : Expr R.signature u v}
    {g : Expr R.signature v w} (hf : Expr.IdOnly f) {p q : ℕ → Option ℕ} (hg : SquareProp R laws p q v w g) :
    SquareProp R laws p q u w (Expr.comp f g) :=
  squareProp_comp laws (squareProp_idOnly laws f hf fun _ _ => rfl) hg

end Layers

section CrossDual

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The dual colour passing a word carries the readers of the word** (Lemma 14.51: the crossings respect the
numbered parts number by number): when the cup and the colour passing the word have the label one at their roots and
the colour passing `Y` from its right carries the readers of `Y` at the positions `p` from before the colour to after
it, the dual colour passing `Y` from its left carries them from after the dual colour to before it. -/
theorem squareProp_crossDualXW {Y : List (Fin R.letters)} {c c₁ c'₀ c'₁ : Fin R.letters}
    (cA : OExpr R.signature [] [c₁, c'₁]) (Lx : OExpr R.signature ([] ++ (Y ++ [c₁])) ([c] ++ Y))
    (kA : OExpr R.signature [c'₀, c] []) (hcA : TopOne laws cA) (hL : TopOne laws Lx) (p : ℕ → Option ℕ)
    (hsq : SquareProp R laws (R.appendPosO Y p fun _ => none) (R.appendPosO [c] (fun _ => none) p) _ _ Lx) :
    SquareProp R laws (R.appendPosO [c'₀] (fun _ => none) (R.appendPosO Y p fun _ => none))
      (R.appendPosO Y p fun _ => none) _ _ (Section14Record.crossDualXW cA Lx kA) := by
  unfold Section14Record.crossDualXW
  -- the cup layer
  have hA := squareProp_tensor laws (squareProp_id laws [c'₀] (fun _ => none))
    (squareProp_tensor laws (squareProp_id laws Y p) (squareProp_none laws cA) hcA)
    (topOne_tensor laws (topOne_id laws Y) hcA)
  -- the crossing layer
  have hB := squareProp_tensor laws (squareProp_id laws [c'₀] (fun _ => none))
    (squareProp_tensor laws hsq (squareProp_id laws [c'₁] (fun _ => none)) (topOne_id laws _))
    (topOne_tensor laws hL (topOne_id laws _))
  -- the cap layer
  have hC := squareProp_tensor laws (squareProp_none laws kA)
    (squareProp_tensor laws (squareProp_id laws Y p) (squareProp_id laws [c'₁] (fun _ => none)) (topOne_id laws _))
    (topOne_tensor laws (topOne_id laws _) (topOne_id laws _))
  refine squareProp_comp laws hA (squareProp_castSource laws _ ?_)
  refine squareProp_congr laws (p := R.appendPosO [c'₀] (fun _ => none)
      (R.appendPosO ([] ++ (Y ++ [c₁])) (R.appendPosO Y p fun _ => none) fun _ => none))
    (q := R.appendPosO Y p fun _ => none) ?_ (fun _ _ => rfl) ?_
  · intro k _
    simp only [RecordDatum.appendPosO, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> first | rfl | omega
  refine squareProp_comp laws hB (squareProp_castSource laws _ ?_)
  refine squareProp_congr laws (p := R.appendPosO [c'₀, c] (fun _ => none) (R.appendPosO Y p fun _ => none))
    (q := R.appendPosO [] (fun _ => none) (R.appendPosO Y p fun _ => none)) ?_ ?_ hC
  · intro k _
    simp only [RecordDatum.appendPosO, List.length_append, List.length_cons, List.length_nil]
    split_ifs <;> first | rfl | omega
  · intro k _
    simp only [RecordDatum.appendPosO, List.length_nil]
    split_ifs <;> first | rfl | omega

end CrossDual

section LetterSquare

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A crossing carrying the reader of the letter at every slot carries it at optional positions**: the reader of the
letter before the colour at `p 0` is carried to the letter after the colour. -/
theorem square_appPos_of_optPos {a b d : Fin R.letters}
    (M : Matrix (R.Reg × WordIdx R.letterDim [d, a]) (R.Reg × WordIdx R.letterDim [a, b]) L.K)
    (h : ∀ n : ℕ, M * R.selAtO laws [a, b] (optPos [some n, none]) = R.selAtO laws [d, a] (optPos [none, some n]) * M)
    (p : ℕ → Option ℕ) :
    M * R.selAtO laws [a, b] (appPos 1 p fun _ => none) = R.selAtO laws [d, a] (appPos 1 (fun _ => none) p) * M := by
  cases hp : p 0 with
  | none =>
    rw [R.selAtO_congr laws [a, b] (appPos 1 p fun _ => none) (fun _ => none) ?_,
      R.selAtO_congr laws [d, a] (appPos 1 (fun _ => none) p) (fun _ => none) ?_, R.selAtO_none laws,
      R.selAtO_none laws, Matrix.mul_one, Matrix.one_mul]
    · intro k hk
      rcases k with _ | _ | k <;> simp [appPos, hp] at hk ⊢
    · intro k hk
      rcases k with _ | _ | k <;> simp [appPos, hp] at hk ⊢
  | some n =>
    rw [R.selAtO_congr laws [a, b] (appPos 1 p fun _ => none) (optPos [some n, none]) ?_,
      R.selAtO_congr laws [d, a] (appPos 1 (fun _ => none) p) (optPos [none, some n]) ?_]
    · exact h n
    · intro k hk
      rcases k with _ | _ | k <;> simp [appPos, optPos, hp] at hk ⊢
    · intro k hk
      rcases k with _ | _ | k <;> simp [appPos, optPos, hp] at hk ⊢

/-- **A coupon passing the reference, retyped along its words, carries the reader of the letter** when `1 ⊗ B` does, at
every slot; its label at the root is one. -/
theorem castCoupon_square_topOne (k : Fin R.signature.coupons) {a b d : Fin R.letters}
    (hin : R.signature.input k = [a, b]) (hout : R.signature.output k = [d, a])
    (B : Matrix (WordIdx R.letterDim [d, a]) (WordIdx R.letterDim [a, b]) L.K) (hB : HEq (R.signatureMat k) B)
    (hpass : PassesReference [a, b] [d, a] B)
    (hsq : ∀ n : ℕ, ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B) * R.selAtO laws [a, b] (optPos [some n, none]) =
      R.selAtO laws [d, a] (optPos [none, some n]) * ((1 : Matrix R.Reg R.Reg L.K) ⊗ₖ B)) :
    (∀ p : ℕ → Option ℕ, SquareProp R laws (appPos 1 p fun _ => none) (appPos 1 (fun _ => none) p) _ _
      (castTarget hout (castSource hin (Expr.coupon k)))) ∧
      TopOne laws (castTarget hout (castSource hin (Expr.coupon k))) := by
  refine ⟨fun p ℓ hc => ?_, topOne_castTarget laws hout (topOne_castSource laws hin (topOne_coupon laws k
    (naturalCoupon_of_passes laws k (passesReference_of_heq hin.symm hout.symm B _ hB.symm hpass))))⟩
  rw [unitOf_castCoupon_of_passes laws k hin hout B hB hpass ℓ hc]
  exact square_appPos_of_optPos laws _ hsq p

end LetterSquare

section TypedLayers

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {S : CouponSignature n} {H : Type} [Group H]
  {T : LiftedLetters R n H} {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K}
  (I : T.CouponImage mat) (laws : R.Laws)

/-- **The typed images carry the readers** at the positions `p` of their input to `q` of their output, at every right
lift. -/
def TSq (p q : ℕ → Option ℕ) {u v : List (Fin n)} (e : OExpr S u v) : Prop :=
  ∀ ρ (h : Expr.Untwisted T.σ e), SquareProp R laws p q _ _ (LiftedLetters.typedImage I ρ e h)

/-- **The typed images have the label one at their roots**, at every right lift. -/
def TTop {u v : List (Fin n)} (e : OExpr S u v) : Prop :=
  ∀ ρ (h : Expr.Untwisted T.σ e), TopOne laws (LiftedLetters.typedImage I ρ e h)

theorem tsq_comp {u v w : List (Fin n)} {f : OExpr S u v} {g : OExpr S v w} {p q r : ℕ → Option ℕ}
    (hf : TSq I laws p q f) (hg : TSq I laws q r g) : TSq I laws p r (Expr.comp f g) := fun ρ h =>
  squareProp_comp laws (hf ρ h.1) (hg ρ h.2)

theorem ttop_comp {u v w : List (Fin n)} {f : OExpr S u v} {g : OExpr S v w} (hf : TTop I laws f)
    (hg : TTop I laws g) : TTop I laws (Expr.comp f g) := fun ρ h =>
  topOne_comp laws (hf ρ h.1) (hg ρ h.2)

theorem tsq_congr {u v : List (Fin n)} {e : OExpr S u v} {p q p' q' : ℕ → Option ℕ}
    (hp : ∀ k < u.length, p k = p' k) (hq : ∀ k < v.length, q k = q' k) (h : TSq I laws p q e) :
    TSq I laws p' q' e := fun ρ he =>
  squareProp_congr laws (fun k hk => hp k (by rwa [T.length_word] at hk))
    (fun k hk => hq k (by rwa [T.length_word] at hk)) (h ρ he)

theorem tsq_id (w : List (Fin n)) {p q : ℕ → Option ℕ} (hpq : ∀ k < w.length, p k = q k) :
    TSq I laws p q (Expr.id (S := S) w) := fun ρ _ =>
  squareProp_idOnly laws (Expr.id (S := R.signature) (T.word w (leftLift T.σ w ρ))) trivial fun k hk => hpq k (by rwa [T.length_word] at hk)

theorem ttop_id (w : List (Fin n)) : TTop I laws (Expr.id (S := S) w) := fun _ _ => topOne_id laws _

theorem tsq_castSource {u u' v : List (Fin n)} (hu : u = u') {e : OExpr S u v} {p q : ℕ → Option ℕ}
    (he : TSq I laws p q e) : TSq I laws p q (castSource hu e) := fun ρ h =>
  transfer_sigma (fun a b E => SquareProp R laws p q a b E) (sigma_typedImage_castSrc I ρ hu e h).symm (he ρ _)

theorem tsq_castTarget {u v v' : List (Fin n)} (hv : v = v') {e : OExpr S u v} {p q : ℕ → Option ℕ}
    (he : TSq I laws p q e) : TSq I laws p q (castTarget hv e) := fun ρ h =>
  transfer_sigma (fun a b E => SquareProp R laws p q a b E) (sigma_typedImage_castTgt I ρ hv e h).symm (he ρ _)

theorem ttop_castSource {u u' v : List (Fin n)} (hu : u = u') {e : OExpr S u v} (he : TTop I laws e) :
    TTop I laws (castSource hu e) := fun ρ h =>
  transfer_sigma (fun _ _ E => TopOne laws E) (sigma_typedImage_castSrc I ρ hu e h).symm (he ρ _)

theorem ttop_castTarget {u v v' : List (Fin n)} (hv : v = v') {e : OExpr S u v} (he : TTop I laws e) :
    TTop I laws (castTarget hv e) := fun ρ h =>
  transfer_sigma (fun _ _ E => TopOne laws E) (sigma_typedImage_castTgt I ρ hv e h).symm (he ρ _)

/-- **Typed readers pass the tensor rule**: at the concatenated positions, by the lengths of the untyped words. -/
theorem tsq_tensor {u v u' v' : List (Fin n)} {f : OExpr S u v} {g : OExpr S u' v'} {p q p' q' : ℕ → Option ℕ}
    (hf : TSq I laws p q f) (hg : TSq I laws p' q' g) (htop : TTop I laws g) :
    TSq I laws (appPos u.length p p') (appPos v.length q q') (Expr.tensor f g) := fun ρ h => by
  have key := squareProp_tensor laws (hf (leftLift T.σ v' ρ) h.1) (hg ρ h.2) (htop ρ h.2)
  rw [appendPosO_eq_appPos, appendPosO_eq_appPos, T.length_word, T.length_word] at key
  exact transfer_sigma (fun a b E => SquareProp R laws (appPos u.length p p') (appPos v.length q q') a b E)
    (sigma_typedImage_tensor I ρ f g h).symm key

theorem ttop_tensor {u v u' v' : List (Fin n)} {f : OExpr S u v} {g : OExpr S u' v'} (hf : TTop I laws f)
    (hg : TTop I laws g) : TTop I laws (Expr.tensor f g) := fun ρ h =>
  transfer_sigma (fun _ _ E => TopOne laws E) (sigma_typedImage_tensor I ρ f g h).symm
    (topOne_tensor laws (hf _ h.1) (hg ρ h.2))

/-- The typed images of an expression of identities carry the readers at their places. -/
theorem tsq_idOnly {u v : List (Fin n)} (e : OExpr S u v) (he : Expr.IdOnly e) {p q : ℕ → Option ℕ}
    (hpq : ∀ k < u.length, p k = q k) : TSq I laws p q e := fun ρ h =>
  squareProp_idOnly laws _ (Section14Record.idOnly_typedImage I ρ e h he) fun k hk => hpq k (by rwa [T.length_word] at hk)

/-- A map beside the empty identity on its left: its typed images carry the readers the map's do. -/
theorem tsq_tensor_idNil_left {u v : List (Fin n)} {g : OExpr S u v} {p q : ℕ → Option ℕ} (hg : TSq I laws p q g) :
    TSq I laws p q (Expr.tensor (Expr.id []) g) := fun ρ h =>
  transfer_sigma (fun a b E => SquareProp R laws p q a b E) (sigma_typedImage_tensor I ρ _ g h).symm
    (squareProp_tensor_idNil_left laws (hg ρ h.2))

end TypedLayers

end SymPlGH.Paper.StepsDiscs

namespace SymPlGH.Paper.Section14Record

open SymPlGH.Record.Direct SymPlGH SymPlGH.CopyPartition SymPlGH.Evaluation.Frames SymPlGH.Evaluation.Odd.Record
  SymPlGH.Even.Record SymPlGH.TwoSorted FieldReaderCycle SymPlGH.NativeOwner SymPlGH.Paper.StepsDiscs
open scoped Kronecker

variable {q : ℕ} [Nonempty (Fin q)] {period phasePeriod : ℕ} {P₀ : Presentation q q} {R₀ : ResiduePalette P₀}
  {D : FramedProductData P₀ R₀}
  {L : NativeUniformCodeModel (P := D.presentation) D.residuePalette false
    (Function.Embedding.mk Sum.inl Sum.inl_injective : Fin q ↪ Fin q ⊕ Fin q) D.presentation.field.complexEmbedding}
  {T : NativeUniformCodeModel (P := D.presentation) D.residuePalette true
    (FieldReaderCycle.rightCarryColour q q) D.presentation.field.complexEmbedding}
  {DL : NativeBankShoreData L} {DR : NativeBankShoreData T} {C : D.RightEntranceCarriers DR.control period phasePeriod}
  (X : RouteEntrance D DL DR C) [Fintype (ClassVariant D DL DR C)] [DecidableEq (ClassVariant D DL DR C)]
  (R : RouteTyping) (ex : List PlusKey)

set_option quotPrecheck false
set_option hygiene false

/-- The range section of the field of the route. -/
local notation "𝐟" => rangeSection (routeLetters X).K
/-- The conjugation of the field of the route. -/
local notation "𝐜" => starRingEnd (routeLetters X).K.K
/-- The lifted letters of the expansion on the letters of its untyped datum. -/
local notation "𝐓𝐋𝐔" => routeLiftedU (plusTD X R ex) (rangeSection (routeLetters X).K)
  (starRingEnd (routeLetters X).K.K) (routePerm X) (plusCore X R ex)

set_option maxHeartbeats 4000000 in
/-- **The typed crossing of a colour with one old letter carries the reader of the letter** (Lemma 14.51: the
crossings respect the numbered parts number by number): at every right lift, the reader of the letter before the colour
at the optional position `p 0` is carried to the letter after the colour, and the label at the root is one. -/
theorem plusTypedCrossOne_square (s c : Bool) (y : Letter) (hy : y.1 ∈ (routeLetters X).oldLetters)
    {e₁ : OExpr (plusRD X R ex).signature [plusLo X R ex y, plusLo X R ex (colourAt X R s c)]
      [plusLo X R ex (colourAt X R s c), plusLo X R ex y]}
    (he₁ : crossOneR X R ex s c false y = some e₁) :
    (∀ p : ℕ → Option ℕ, TSq (plusTypedImage X R ex) (plusTD_laws X R ex) (appPos 1 p fun _ => none)
      (appPos 1 (fun _ => none) p) e₁) ∧ TTop (plusTypedImage X R ex) (plusTD_laws X R ex) e₁ := by
  have hmem : PlusKey.cross s c true false y ∈ plusKeysAt X R ex := by
    by_contra hm
    simp [crossOneR, hm] at he₁
  have hyn : y.1 ∈ (routeKeyData X R).names := routeNames_old X R _ hy
  simp only [crossOneR, dite_eq_left_of_eq_true (eq_true hmem), Option.some.injEq] at he₁
  have main : ∀ ρ (h : Expr.Untwisted (𝐓𝐋𝐔).σ e₁), (∀ p : ℕ → Option ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex)
      (appPos 1 p fun _ => none) (appPos 1 (fun _ => none) p) _ _
        (LiftedLetters.typedImage (plusTypedImage X R ex) ρ _ h)) ∧
      TopOne (plusTD_laws X R ex) (LiftedLetters.typedImage (plusTypedImage X R ex) ρ _ h) := by
    intro ρ h
    subst he₁
    have hout₂ := ((plusTD X R ex).tableCoupon_output (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s c true false y) hmem, ρ)))).trans
      (plusCrossR_out X R ex s c y hyn hmem ρ)
    have hin₂ := ((plusTD X R ex).tableCoupon_input (f := 𝐟) (conj := 𝐜) ((plusTypedCouponsOf X R ex).num
          (.inl (plusKeyIdx X R ex (.cross s c true false y) hmem, ρ)))).trans
      (plusCrossR_in X R ex s c y hyn hmem ρ)
    have hsig : (⟨_, _, LiftedLetters.typedImage (plusTypedImage X R ex) ρ _ h⟩ :
        Σ u v, OExpr (plusTDatum X R ex).signature u v) =
        ⟨_, _, SymPlGH.Record.Direct.castTarget (S := (plusTDatum X R ex).signature) hout₂
          (SymPlGH.Record.Direct.castSource (S := (plusTDatum X R ex).signature) hin₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon ((plusTD X R ex).tableCoupon 𝐟 𝐜
          ((plusTypedCouponsOf X R ex).num (.inl (plusKeyIdx X R ex (.cross s c true false y) hmem, ρ))))))⟩ := by
      refine (sigma_typedImage_castSrc _ ρ _ _ _).trans ((sigma_typedImage_castTgt _ ρ _ _ _).trans ?_)
      unfold keyExpr
      refine (sigma_typedImage_castCoupon _ _ _ _ _ _).trans ?_
      refine Eq.trans ?_ ((SymPlGH.Record.Direct.sigma_castTarget hout₂ _).trans
        (SymPlGH.Record.Direct.sigma_castSource hin₂ _)).symm
      exact congrArg (fun k => (⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.coupon k⟩ : Σ u v, OExpr (plusTDatum X R ex).signature u v))
        (routeTypedCoupon_table _ _ _)
    have hplain := EvenDatumCore.transportCoupon_plain (plusTD_rangeSection X R ex) (routeLetters X).conj_emb
      (plusTD_laws X R ex) _ (plusCrossR_in X R ex s c y hyn hmem ρ) (plusCrossR_out X R ex s c y hyn hmem ρ)
      (plusTD_codeNatural_crossR X R ex s c y hy hmem ρ) (plusCross_letterCode X R ex s c y hy hmem ρ)
    have key := castCoupon_square_topOne (plusTD_laws X R ex) _ hin₂ hout₂ _
      (EvenDatumCore.transportMatL_heq (f := 𝐟) (conj := 𝐜) _ (plusCrossR_in X R ex s c y hyn hmem ρ)
        (plusCrossR_out X R ex s c y hyn hmem ρ))
      (EvenDatumCore.transportMatL_passes (plusTD_rangeSection X R ex) _ _ _
        (plusTD_codeNatural_crossR X R ex s c y hy hmem ρ)) hplain.2.1
    exact transfer_sigma (fun u v E => (∀ p : ℕ → Option ℕ, SquareProp (plusTDatum X R ex) (plusTD_laws X R ex)
      (appPos 1 p fun _ => none) (appPos 1 (fun _ => none) p) u v E) ∧ TopOne (plusTD_laws X R ex) E)
      hsig.symm key
  exact ⟨fun p ρ h => (main ρ h).1 p, fun ρ h => (main ρ h).2⟩

set_option maxHeartbeats 1000000 in
/-- **The typed crossing of a colour with a word of old letters carries the readers of the word** (Lemma 14.51: the
crossings respect the numbered parts number by number): at every right lift, the readers of the letters of `Y` at the
optional positions `p` before the colour are carried to the same letters after the colour, letter by letter, and the
label at the root is one. -/
theorem plusTypedCrossWordR_square (s c : Bool) : ∀ (Y : Word), (∀ y ∈ Y, y.1 ∈ (routeLetters X).oldLetters) →
    ∀ {e : OExpr (plusRD X R ex).signature ((Y ++ [colourAt X R s c]).map (plusLo X R ex))
      ((colourAt X R s c :: Y).map (plusLo X R ex))}, crossWordR X R ex s c false Y = some e →
    (∀ p : ℕ → Option ℕ, TSq (plusTypedImage X R ex) (plusTD_laws X R ex) (appPos Y.length p fun _ => none)
      (appPos 1 (fun _ => none) p) e) ∧ TTop (plusTypedImage X R ex) (plusTD_laws X R ex) e
  | [], _, e, he => by
    rw [crossWordR] at he
    cases he
    refine ⟨fun p => tsq_castSource _ _ _ (tsq_id _ _ _ fun k hk => ?_),
      ttop_castSource _ _ _ (ttop_id _ _ _)⟩
    simp only [List.length_cons, List.length_nil] at hk
    obtain rfl : k = 0 := by omega
    simp [appPos]
  | y :: Y, hY, e, he => by
    rw [crossWordR] at he
    obtain ⟨e₁, h₁, h⟩ := Option.bind_eq_some_iff.mp he
    obtain ⟨e₂, h₂, rfl⟩ := Option.map_eq_some_iff.mp h
    have ih := plusTypedCrossWordR_square s c Y (fun z hz => hY z (List.mem_cons_of_mem _ hz)) h₂
    have hl := plusTypedCrossOne_square X R ex s c y (hY y List.mem_cons_self) h₁
    refine ⟨fun p => ?_, ttop_castSource _ _ _ (ttop_castTarget _ _ _ (ttop_comp _ _
      (ttop_tensor _ _ (ttop_id _ _ _) ih.2) (ttop_castSource _ _ _ (ttop_tensor _ _ hl.2 (ttop_id _ _ _)))))⟩
    refine tsq_castSource _ _ _ (tsq_castTarget _ _ _ ?_)
    refine tsq_congr _ _ ?_ ?_ (tsq_comp _ _ (tsq_tensor _ _ (tsq_id _ _ [plusLo X R ex y] (p := p) (q := p)
      fun _ _ => rfl) (ih.1 fun k => p (k + 1)) ih.2) (tsq_castSource _ _ _ (tsq_congr _ _ ?_ (fun _ _ => rfl)
        (tsq_tensor _ _ (hl.1 p) (tsq_id _ _ (Y.map (plusLo X R ex)) (p := fun k => p (k + 1))
          (q := fun k => p (k + 1)) fun _ _ => rfl) (ttop_id _ _ _)))))
    · intro k _
      simp only [appPos, List.length_cons, List.length_nil]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · intro k _
      simp only [appPos, List.length_cons, List.length_nil]
      split_ifs <;> first | rfl | omega | (congr 1; omega)
    · intro k _
      simp only [appPos, List.length_cons, List.length_nil]
      split_ifs <;> first | rfl | omega

section DropLeft

variable {n : ℕ} {S : CouponSignature n} {L : PlanarCounting.Statement.ExactFieldPresentation} {R : RecordDatum L}
  {H : Type} [Group H] {T : LiftedLetters R n H}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  (laws : R.Laws)

theorem dropReads_true_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) :
    dropReads (fun _ => true) (castSource h e) = castSource h (dropReads (fun _ => true) e) := by
  subst h
  rfl

theorem idOnly_castSource {u u' v : List (Fin n)} (h : u = u') (e : OExpr S u v) (he : Expr.IdOnly e) :
    Expr.IdOnly (castSource h e) := by
  subst h
  exact he

/-- **The colour passing a string from its right, expanded, its readers replaced**: its typed images carry the readers
that the typed images of the crossing, its readers replaced, carry. -/
theorem tsq_dropReads_crossLeftXW {Y : List (Fin n)} {c c₁ : Fin n} (E : OExpr S (Y ++ [c]) ([c₁] ++ Y))
    {p q : ℕ → Option ℕ} (hE : TSq I laws p q (dropReads (fun _ => true) E)) :
    TSq I laws p q (dropReads (fun _ => true) (crossLeftXW E)) := by
  change TSq I laws p q (Expr.comp (Expr.tensor (Expr.id []) (dropReads (fun _ => true) E))
    (dropReads (fun _ => true) (castSource (by simp : [c₁] ++ Y = [] ++ ([c₁] ++ Y))
      (Expr.tensor (Expr.id [c₁]) (Expr.id Y)))))
  rw [dropReads_true_castSource]
  exact tsq_comp I laws (tsq_tensor_idNil_left I laws hE)
    (tsq_idOnly I laws _ (idOnly_castSource _ (Expr.tensor (Expr.id [c₁]) (Expr.id Y)) ⟨trivial, trivial⟩)
      fun _ _ => rfl)

end DropLeft

end SymPlGH.Paper.Section14Record
