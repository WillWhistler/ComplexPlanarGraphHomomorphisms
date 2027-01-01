module

public import SymPlGH.Evaluation.Odd.Record.TransportTensor
public import SymPlGH.Evaluation.Odd.Record.RowsSummed
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStrandCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenReadCupSplit
public import SymPlGH.Evaluation.Odd.Record.Even.EvenTableCompat
public import SymPlGH.Evaluation.Odd.Record.Even.EvenStripRead
public import SymPlGH.Even.Direct.RecordSelectLayers
public import SymPlGH.Even.Direct.RouteCore.RouteCoreStripsLift
public import SymPlGH.Even.Direct.Typed.TypedWordNodes
public import SymPlGH.Even.Direct.Route.RouteTypedLinks
public import SymPlGH.Even.Direct.Route.RouteTies
public import SymPlGH.Even.Direct.Typed.TypedCoreVanish

/-!
# Typed gates vanishing between selections off their diagonal

Lemmas 13.27, 14.23 and 14.37, at the lifts of the
letters (Lemma 13.25).

A map vanishes between the selections failing a relation of their positions (`SelVanish`) when it is zero between the
selected parts of its output and of its input at positions failing the relation. The selections of a word sum to the
identity and are idempotent, so composites vanish off the composite relation (`SelVanish.mul`), a map vanishing off the
empty relation kills every selected input (`SelVanish.mul_selAt_eq_zero`), and by the tensor rule of Lemma 13.27 a
tensor
product vanishes off the conjunction of the two relations, the first at its input positions moved by the list of the
second branch (`selVanish_tensor`). A map keeping the selected parts off the summed letters vanishes off its output
positions there (`selVanish_of_selMapS`). At the nodes of an expression at every consistent labelling (`NodeSV`), and
at the typed images of an expression at every right lift (`TypedSV`), these give the rules of composites, of tensor
products whose second branch is forced at every lift (of list `1`), of identities and of retyped coupons.

A read gate (Lemma 14.37) is a map followed by the readers of its far word and of its dual word beside the identity of
the
inner port. When the map pairs the `k`-th far letter with the `k`-th dual letter from the end, the read gate vanishes
off the diagonal of its readers (`vanishNodes_readGate`, the read gate clause of `Expr.VanishNodes`). The typed gate
fold of gates pairing their far and dual letters pairs its far and dual words (`typedSV_gateFold`), so the typed read
gate vanishes off its diagonal (`vanishNodes_typedReadFold`). The gate of a letter on the enlarged leg (`gateY`) pairs
the letter with its dual letter at the typed datum when the genuine cups and caps are diagonal and the passages of the
rails carry the letter (`typedSV_legMid`, `typedSV_leftPass`, `typedSV_rotSnake`, `typedSV_rightPass`,
`typedSV_gateY`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Record.Direct

open SymPlGH SymPlGH.Evaluation.Odd.Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Sandwich

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map vanishes between the selections failing a relation of their positions**: between the selections at the
output positions `q` and the input positions `p` it is zero unless `rel q p`. -/
def SelVanish {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K)
    (rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ q p, ¬ rel q p → R.selAt laws v q * X * R.selAt laws u p = 0

variable {laws}

/-- Vanishing between selections is monotone in the relation. -/
theorem SelVanish.mono {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {rel rel' : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (h : SelVanish laws X rel) (hr : ∀ q p, rel q p → rel' q p) :
    SelVanish laws X rel' :=
  fun q p hn => h q p fun h' => hn (hr q p h')

/-- **Composites vanish between the selections failing the composite relation**: the selections of the middle word
sum to the identity and are idempotent. -/
theorem SelVanish.mul {u v w : List (Fin R.letters)}
    {Y : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim v) L.K}
    {Z : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    {relY relZ rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (hY : SelVanish laws Y relY) (hZ : SelVanish laws Z relZ)
    (hr : ∀ q m p, relY q m → relZ m p → rel q p) : SelVanish laws (Y * Z) rel := by
  intro q p hn
  rw [Matrix.mul_assoc, Matrix.mul_assoc, sum_selAt_mul laws v (Z * R.selAt laws u p), Matrix.mul_sum,
    Matrix.mul_sum]
  refine Finset.sum_eq_zero fun c _ => ?_
  by_cases h1 : relY q c.pos
  · have h2 : ¬ relZ c.pos p := fun h2 => hn (hr q c.pos p h1 h2)
    have hz := hZ c.pos p h2
    rw [← Matrix.mul_assoc (R.selAt laws v c.pos) Z (R.selAt laws u p), hz, Matrix.mul_zero, Matrix.mul_zero]
  · have hz := hY q c.pos h1
    calc R.selAt laws w q * (Y * (R.selAt laws v c.pos * (Z * R.selAt laws u p)))
        = R.selAt laws w q * Y * R.selAt laws v c.pos * (Z * R.selAt laws u p) := by
          simp only [Matrix.mul_assoc]
      _ = 0 := by rw [hz, Matrix.zero_mul]

/-- A map vanishing between all selections is zero on every selected input. -/
theorem SelVanish.mul_selAt_eq_zero {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K}
    (h : SelVanish laws X fun _ _ => False) (p : ℕ → ℕ) : X * R.selAt laws u p = 0 := by
  rw [sum_selAt_mul laws v (X * R.selAt laws u p)]
  refine Finset.sum_eq_zero fun c _ => ?_
  rw [← Matrix.mul_assoc]
  exact h c.pos p id

/-- The identity carries every position. -/
theorem selVanish_one (w : List (Fin R.letters)) :
    SelVanish laws (1 : Matrix (R.Reg × WordIdx R.letterDim w) (R.Reg × WordIdx R.letterDim w) L.K)
      (fun q p => R.Agree w q p) := by
  intro q p hn
  rw [Matrix.mul_one, R.selAt_mul laws]
  simp [hn]

/-- **Tensor products vanish between the selections failing either relation** (Lemma 13.27): the first map sees its
input positions moved by the list of the second branch. -/
theorem selVanish_tensor {u v u' v' : List (Fin R.letters)} (f : OExpr R.signature u v)
    (g : OExpr R.signature u' v')
    (ℓ : Expr.Labels R.Perms R.readerCount (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g))
    (hc : R.ConsistentNode laws (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) ℓ)
    {rel₁ rel₂ : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hf : SelVanish laws (R.unitOf laws f ℓ.2.1) rel₁) (hg : SelVanish laws (R.unitOf laws g ℓ.2.2) rel₂) :
    SelVanish laws (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) ℓ) fun q p =>
      rel₁ q (R.movePos (R.topLabel g ℓ.2.2) u p) ∧ rel₂ (fun k => q (k + v.length)) (fun k => p (k + u.length)) := by
  intro q p hn
  have hq : R.Agree (v ++ v') q (R.appendPos v q fun k => q (k + v.length)) := by
    intro k _
    unfold RecordDatum.appendPos
    split_ifs with hk
    · rfl
    · congr 1
      omega
  have hp : R.Agree (u ++ u') p (R.appendPos u p fun k => p (k + u.length)) := by
    intro k _
    unfold RecordDatum.appendPos
    split_ifs with hk
    · rfl
    · congr 1
      omega
  have key := R.tensorConj_selIn laws (wordPassage (R.refPassage laws) u) (R.slotNatural_wordPassage laws u)
    (h := R.topLabel g ℓ.2.2) (Z := R.termOf laws f ℓ.2.1) (X := R.termOf laws g ℓ.2.2)
    (Ts := R.selAt laws u p) (Ths := R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p))
    (St := R.selAt laws u' fun k => p (k + u.length))
    (R.selAt_rightLin laws u p) (R.selAt_slotAction laws _ u p) (fun x => R.term_twistedLeft laws g ℓ.2.2 x)
  have hM : RightLin (R.regAlgebra laws) (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
      (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) * R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p)) :=
    RightLin.mul (R.term_rightLin laws f ℓ.2.1) (R.selAt_rightLin laws u _)
  have hcomm := R.passOn_onFirst_comm laws (wordPassage (R.refPassage laws) u)
    (wordPassage (R.refPassage laws) v) hM (Sq := R.selAt laws v' fun k => q (k + v.length))
    (fun x => R.selAt_leftLinear laws v' _ x)
  rw [R.selAt_congr laws (v ++ v') hq, R.selAt_congr laws (u ++ u') hp, R.unitOf_tensor laws f g ℓ hc,
    R.selAt_append laws, R.selAt_append laws, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    Matrix.mul_assoc, key]
  have e : firstOn (R.selAt laws v q) (WordIdx R.letterDim v') *
      passOn (wordPassage (R.refPassage laws) v) (R.selAt laws v' fun k => q (k + v.length)) *
      (onFirst (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) *
        R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p) * (wordPassage (R.refPassage laws) u).cinv)
          (WordIdx R.letterDim v') *
        onSecond (WordIdx R.letterDim u) (atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) *
          R.selAt laws u' fun k => p (k + u.length)) *
        passFirst (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u')) =
      onFirst (R.selAt laws v q * (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) *
        R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p)) * (wordPassage (R.refPassage laws) u).cinv)
          (WordIdx R.letterDim v') *
        onSecond (WordIdx R.letterDim u) (R.selAt laws v' (fun k => q (k + v.length)) *
          (atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) * R.selAt laws u' fun k => p (k + u.length))) *
        passFirst (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u') := by
    rw [Matrix.mul_assoc (atUnit _ _) _ (wordPassage (R.refPassage laws) u).cinv] at hcomm
    calc _ = firstOn (R.selAt laws v q) (WordIdx R.letterDim v') *
          (passOn (wordPassage (R.refPassage laws) v) (R.selAt laws v' fun k => q (k + v.length)) *
            onFirst (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) *
              (R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p) * (wordPassage (R.refPassage laws) u).cinv))
                (WordIdx R.letterDim v')) *
          onSecond (WordIdx R.letterDim u) (atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) *
            R.selAt laws u' fun k => p (k + u.length)) *
          passFirst (wordPassage (R.refPassage laws) u) (WordIdx R.letterDim u') := by
            simp only [Matrix.mul_assoc]
      _ = _ := by
            rw [hcomm, ← Matrix.mul_assoc, RecordDatum.firstOn_mul_onFirst (R := R)]
            simp only [onSecond_mul, Matrix.mul_assoc]
  rw [e]
  by_cases h₁ : rel₁ q (R.movePos (R.topLabel g ℓ.2.2) u p)
  · have h₂ : ¬ rel₂ (fun k => q (k + v.length)) (fun k => p (k + u.length)) := fun h₂ => hn ⟨h₁, h₂⟩
    have hz := hg _ _ h₂
    have hz' : R.selAt laws v' (fun k => q (k + v.length)) * (atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) *
        R.selAt laws u' fun k => p (k + u.length)) = 0 := by
      rw [← Matrix.mul_assoc]
      exact hz
    rw [hz', onSecond_zero', Matrix.mul_zero, Matrix.zero_mul]
    ext a b
    simp
  · have hz := hf _ _ h₁
    have hz' : R.selAt laws v q * (atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) *
        R.selAt laws u (R.movePos (R.topLabel g ℓ.2.2) u p)) = 0 := by
      rw [← Matrix.mul_assoc]
      exact hz
    rw [hz', Matrix.zero_mul, onFirst_zero', Matrix.zero_mul, Matrix.zero_mul]
    ext a b
    simp

/-- The transported readers vanish at a position off the slots of its letter. -/
theorem selAt_eq_zero_of_le (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ) (k : ℕ) (hk : k < u.length),
    R.readerCount u[k] ≤ p k → R.selAt laws u p = 0
  | [], _, _, hk, _ => absurd hk (Nat.not_lt_zero _)
  | a :: u, p, 0, _, h => by
      have h0 : R.readerAt a (p 0) = 0 := by
        unfold RecordDatum.readerAt
        simp only [show ¬ p 0 < R.readerCount a from Nat.not_lt.mpr h, ↓reduceDIte]
      have hf : firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) = 0 := by
        rw [h0]
        ext ⟨i, y, w⟩ ⟨b, z, x⟩
        simp [firstOn]
      change firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
        passOn (R.refPassage laws a) (R.selAt laws u fun k => p (k + 1)) = 0
      rw [hf, Matrix.zero_mul]
  | a :: u, p, k + 1, hk, h => by
      have hs : R.selAt laws u (fun j => p (j + 1)) = 0 :=
        selAt_eq_zero_of_le laws u (fun j => p (j + 1)) k (by simpa using hk) h
      have hp : passOn (R.refPassage laws a) (R.selAt laws u fun j => p (j + 1)) = 0 := by
        have h' : onSecond (Fin (R.letterDim a))
            (0 : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim u) L.K) = 0 := by
          ext ⟨y, p⟩ ⟨y', q⟩
          simp [onSecond]
        rw [hs, passOn, h', Matrix.mul_zero, Matrix.zero_mul]
      change firstOn (R.readerAt a (p 0)) (WordIdx R.letterDim u) *
        passOn (R.refPassage laws a) (R.selAt laws u fun k => p (k + 1)) = 0
      rw [hp, Matrix.mul_zero]

/-- A position function within the slots of the letters of a word is that of a selected word. -/
theorem exists_selWord_of_lt {u : List (Fin R.letters)} {p : ℕ → ℕ}
    (hp : ∀ k (hk : k < u.length), p k < R.readerCount u[k]) :
    ∃ su : SelWord R, SelWord.letters su = u ∧ R.Agree u (R.posOf su) p := by
  let c : R.SlotChoice u := fun k => ⟨p k, hp k k.isLt⟩
  refine ⟨c.toSel, c.letters_toSel, fun k hk => ?_⟩
  rw [c.posOf_toSel]
  simp [RecordDatum.SlotChoice.pos, hk, c]

/-- **A map keeping the selected parts off the summed letters vanishes off its output positions** there: between the
selections at `q` and at `p` it is zero unless `p` is the position function of a selected word whose output
positions agree with `q` off the summed letters. -/
theorem selVanish_of_selMapS (sm : Fin R.letters → Bool) {u v : List (Fin R.letters)}
    {X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K} (out : SelWord R → ℕ → ℕ)
    (h : ∀ su : SelWord R, SelWord.letters su = u → SelMapS laws sm X (R.posOf su) (out su)) :
    SelVanish laws X fun q p => ∃ su : SelWord R, SelWord.letters su = u ∧ R.Agree u (R.posOf su) p ∧
      AgreeS sm v (out su) q := by
  intro q p hn
  by_cases hp : ∀ k (hk : k < u.length), p k < R.readerCount u[k]
  · obtain ⟨su, hsu, ha⟩ := exists_selWord_of_lt hp
    rw [selAt_eq_of_agree laws u (fun k hk => (ha k hk).symm), Matrix.mul_assoc]
    exact h su hsu q fun hq => hn ⟨su, hsu, ha, hq⟩
  · simp only [not_forall, not_lt] at hp
    obtain ⟨k, hk, hle⟩ := hp
    rw [selAt_eq_zero_of_le laws u p k hk hle, Matrix.mul_zero]

end Sandwich

/-! ## Nodes vanishing between selections -/

section Nodes

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A node vanishes between the selections failing a relation** of their positions, at every consistent labelling. -/
def NodeSV {u v : List (Fin R.letters)} (e : OExpr R.signature u v) (rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ ℓ : Expr.Labels R.Perms R.readerCount e, R.ConsistentNode laws e ℓ → SelVanish laws (R.unitOf laws e ℓ) rel

variable {laws}

/-- Node vanishing is monotone in the relation. -/
theorem NodeSV.mono {u v : List (Fin R.letters)} {e : OExpr R.signature u v} {rel rel' : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (h : NodeSV laws e rel) (hr : ∀ q p, rel q p → rel' q p) : NodeSV laws e rel' :=
  fun ℓ hc => (h ℓ hc).mono hr

/-- Every node vanishes for the full relation. -/
theorem nodeSV_true {u v : List (Fin R.letters)} (e : OExpr R.signature u v) : NodeSV laws e fun _ _ => True :=
  fun _ _ _ _ hn => absurd trivial hn

/-- Casting the bend keeps node vanishing. -/
theorem nodeSV_castExpr {u v u' v' : List (Fin R.letters)} (hu : u = u') (hv : v = v') (e : OExpr R.signature u v)
    {rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop} : NodeSV laws (Bend.castExpr hu hv e) rel ↔ NodeSV laws e rel := by
  subst hu hv
  exact Iff.rfl

/-- Casting the target keeps node vanishing. -/
theorem nodeSV_castTarget {u v v' : List (Fin R.letters)} (h : v = v') (e : OExpr R.signature u v)
    {rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop} : NodeSV laws (castTarget h e) rel ↔ NodeSV laws e rel := by
  subst h
  exact Iff.rfl

/-- The identity carries every position. -/
theorem nodeSV_id (w : List (Fin R.letters)) :
    NodeSV laws (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) w) fun q p => R.Agree w q p :=
  fun ℓ hc => by
    rw [R.unitOf_id laws w ℓ hc]
    exact selVanish_one w

/-- **A composite vanishes between the selections failing the composite relation.** -/
theorem nodeSV_comp {u v w : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature v w}
    {r₁ r₂ r : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (hf : NodeSV laws f r₁) (hg : NodeSV laws g r₂)
    (hr : ∀ q m p, r₂ q m → r₁ m p → r q p) : NodeSV laws (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) r :=
  fun ℓ hc => by
    rw [R.unitOf_comp laws f g ℓ hc]
    exact SelVanish.mul (hg ℓ.2.2 hc.2.1) (hf ℓ.2.1 hc.1) hr

/-- Moving positions by the list `1` keeps them. -/
theorem movePos_one : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ), R.movePos 1 u p = p
  | [], _ => rfl
  | a :: u, p => by
      funext k
      cases k with
      | zero =>
          show R.moveAt 1 a (p 0) = p 0
          unfold RecordDatum.moveAt
          split_ifs
          · rw [RecordDatum.readerAct_one]
          · rfl
      | succ k =>
          show R.movePos 1 u (fun j => p (j + 1)) k = p (k + 1)
          rw [movePos_one u]

/-- **A tensor product of list `1` on its second branch vanishes between the selections failing either relation**
(Lemma 13.27). -/
theorem nodeSV_tensor {u v u' v' : List (Fin R.letters)} {f : OExpr R.signature u v} {g : OExpr R.signature u' v'}
    {r₁ r₂ : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (hf : NodeSV laws f r₁) (hg : NodeSV laws g r₂)
    (hg1 : ∀ ℓ, R.ConsistentNode laws g ℓ → R.topLabel g ℓ = 1) :
    NodeSV laws (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) fun q p =>
      r₁ q p ∧ r₂ (fun k => q (k + v.length)) (fun k => p (k + u.length)) := fun ℓ hc => by
  have key := selVanish_tensor f g ℓ hc (hf ℓ.2.1 hc.1) (hg ℓ.2.2 hc.2.1)
  rw [hg1 ℓ.2.2 hc.2.1] at key
  simp only [movePos_one] at key
  exact key

/-- **A layer of readers carries the positions of its slots**: between two selections it vanishes unless both agree
with its slots. -/
theorem selVanish_readsOn (ls : List (Fin R.letters))
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) ls))
    (hc : R.ConsistentNode laws (readsOn ls) ℓ) :
    SelVanish laws (R.unitOf laws (readsOn ls) ℓ) fun q p =>
      R.Agree ls q (readsPos ls ℓ) ∧ R.Agree ls (readsPos ls ℓ) p := by
  intro q p hn
  rw [unitOf_readsOn laws ls ℓ hc, R.selAt_mul laws]
  by_cases h1 : R.Agree ls q (readsPos ls ℓ)
  · have h2 : ¬ R.Agree ls q p := fun h2 => hn ⟨h1, fun k hk => (h1 k hk).symm.trans (h2 k hk)⟩
    rw [ite_eq_left h1, R.selAt_mul laws, ite_eq_right h2]
  · rw [ite_eq_right h1, Matrix.zero_mul]

end Nodes

/-! ## The read gates -/

section ReadGate

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws}

variable (laws) in
/-- **A read gate vanishes off the diagonal of its readers** (Lemmas 14.23 and 14.37): when the map before the reader
layer
pairs the `k`-th letter of the far word with the `k`-th letter from the end of the dual word, a selection of the input
not killed by the composite reads the two words on the diagonal. -/
theorem vanishNodes_readGate (carries : Fin R.signature.coupons → Bool) {u A M B : List (Fin R.letters)}
    (F : OExpr R.signature u (A ++ (M ++ B))) (hAB : B.length = A.length) (hR : readSlots F = [])
    (hF : NodeSV laws F fun q _ => ∀ k < A.length, q k = q (A.length + M.length + (A.length - 1 - k))) :
    Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp F
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn A)
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id M) (readsOn B)))) := by
  have hcap : ¬ (Expr.IsReads F ∧ Expr.IsCoupon (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn A)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id M)
        (readsOn (S := R.signature) B)))) := fun h => h.2
  have hgate : readSlots F = [] ∧ Expr.IsGateReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn A)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id M)
        (readsOn (S := R.signature) B))) := ⟨hR, isGateReads_readsOn A M B⟩
  by_cases hocc : Expr.occHead carries F = true ∧ Expr.IsReads (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn A)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id M)
        (readsOn (S := R.signature) B)))
  · simp only [Expr.VanishNodes, hocc, and_self, ↓reduceIte]
  simp only [Expr.VanishNodes, hocc, hcap, hgate, and_self, ↓reduceIte]
  intro ℓ σ _ hc hnd
  have hcG := hc.2.1
  have hcG₂ := hcG.2.1
  have hA := selVanish_readsOn A ℓ.2.2.2.1 hcG.1
  have hM : SelVanish laws (R.unitOf laws (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) M)
      ℓ.2.2.2.2.2.1) fun q p => R.Agree M q p := by
    rw [R.unitOf_id laws M _ hcG₂.1]
    exact selVanish_one M
  have hB := selVanish_readsOn B ℓ.2.2.2.2.2.2 hcG₂.2.1
  have hG₂ := selVanish_tensor _ _ ℓ.2.2.2.2 hcG₂ hM hB
  have htop : R.topLabel (SymPlGH.Evaluation.Odd.Record.Expr.tensor
      (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) M) (readsOn B)) ℓ.2.2.2.2 = 1 := by
    change ℓ.2.2.2.2.1 = 1
    rw [hcG₂.2.2, readsOn_topLabel B _ hcG₂.2.1, mul_one]
    exact hcG₂.1
  have hG := selVanish_tensor _ _ ℓ.2.2 hcG hA hG₂
  rw [htop] at hG
  simp only [movePos_one] at hG
  rw [R.unitOf_comp laws _ _ ℓ hc]
  refine SelVanish.mul_selAt_eq_zero (SelVanish.mul hG (hF ℓ.2.1 hc.1) fun q m p hqm hmp => hnd ?_) _
  obtain ⟨⟨-, hAm⟩, -, -, hBm⟩ := hqm
  have hvals : readVals (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn A)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (S := R.signature) M)
        (readsOn B))) ℓ.2.2 = readVals (readsOn A) ℓ.2.2.2.1 ++ readVals (readsOn B) ℓ.2.2.2.2.2.2 := by
    change readVals (readsOn A) ℓ.2.2.2.1 ++ ([] ++ readVals (readsOn B) ℓ.2.2.2.2.2.2) = _
    rw [List.nil_append]
  unfold ReadGateDiag
  rw [hvals, List.length_append, length_readVals_readsOn, length_readVals_readsOn, hAB]
  intro k hk
  have hk' : k < A.length := by omega
  have e1 : (readVals (readsOn A) ℓ.2.2.2.1 ++ readVals (readsOn B) ℓ.2.2.2.2.2.2).getD k 0 =
      readsPos A ℓ.2.2.2.1 k := by
    rw [List.getD_append _ _ _ _ (by rw [length_readVals_readsOn]; exact hk'), getD_readVals_readsOn]
  have e2 : (readVals (readsOn A) ℓ.2.2.2.1 ++ readVals (readsOn B) ℓ.2.2.2.2.2.2).getD
      ((A.length + A.length) / 2 + (A.length + A.length) / 2 - 1 - k) 0 =
      readsPos B ℓ.2.2.2.2.2.2 (A.length - 1 - k) := by
    have h2 : (A.length + A.length) / 2 = A.length := by omega
    rw [h2, List.getD_append_right _ _ _ _ (by rw [length_readVals_readsOn]; omega),
      getD_readVals_readsOn, length_readVals_readsOn]
    congr 1
    omega
  dsimp only
  rw [e1, e2]
  have hm1 := hAm k hk'
  have hm2 := hmp k hk'
  have hm3 := hBm (A.length - 1 - k) (by omega)
  simp only at hm3
  rw [hm1, hm2, hm3]
  congr 1
  omega

end ReadGate

/-! ## Typed images vanishing between selections -/

section Typed

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} (I : T.CouponImage mat)
  (laws : R.Laws)

/-- **The typed images of an expression vanish between the selections failing a relation**, at every right lift. -/
def TypedSV {u v : List (Fin n)} (e : OExpr S u v) (rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop) : Prop :=
  ∀ (ρ : H) (h : Expr.Untwisted T.σ e), NodeSV laws (LiftedLetters.typedImage I ρ e h) rel

variable {I laws}

/-- Typed vanishing is monotone in the relation. -/
theorem TypedSV.mono {u v : List (Fin n)} {e : OExpr S u v} {rel rel' : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (h : TypedSV I laws e rel) (hr : ∀ q p, rel q p → rel' q p) : TypedSV I laws e rel' :=
  fun ρ hU => (h ρ hU).mono hr

/-- Every expression vanishes typed for the full relation. -/
theorem typedSV_true {u v : List (Fin n)} (e : OExpr S u v) : TypedSV I laws e fun _ _ => True :=
  fun _ _ => nodeSV_true _

/-- Casting the source keeps typed vanishing. -/
theorem typedSV_castSource {u u' v : List (Fin n)} (hu : u = u') (e : OExpr S u v)
    {rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop} : TypedSV I laws (castSource hu e) rel ↔ TypedSV I laws e rel := by
  subst hu
  exact Iff.rfl

/-- Casting the target keeps typed vanishing. -/
theorem typedSV_castTarget {u v v' : List (Fin n)} (hv : v = v') (e : OExpr S u v)
    {rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop} : TypedSV I laws (castTarget hv e) rel ↔ TypedSV I laws e rel := by
  subst hv
  exact Iff.rfl

/-- The typed identity carries every position. -/
theorem typedSV_id (w : List (Fin n)) :
    TypedSV I laws (SymPlGH.Evaluation.Odd.Record.Expr.id (S := S) w) fun q p => ∀ k < w.length, q k = p k :=
  fun ρ _ => (nodeSV_id (T.word w (leftLift T.σ w ρ))).mono fun q p h k hk =>
    h k (by rw [LiftedLetters.length_word]; exact hk)

/-- **The typed image of a composite vanishes between the selections failing the composite relation.** -/
theorem typedSV_comp {u v w : List (Fin n)} {f : OExpr S u v} {g : OExpr S v w}
    {r₁ r₂ r : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (hf : TypedSV I laws f r₁) (hg : TypedSV I laws g r₂)
    (hr : ∀ q m p, r₂ q m → r₁ m p → r q p) : TypedSV I laws (SymPlGH.Evaluation.Odd.Record.Expr.comp f g) r :=
  fun ρ h => nodeSV_comp (hf ρ h.1) (hg ρ h.2) hr

variable (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1)

include hB1 in
/-- **The typed image of a tensor product whose second branch is forced at every lift vanishes between the selections
failing either relation** (Lemma 13.27): the typed image of the second branch carries the list `1`. -/
theorem typedSV_tensor {u v u' v' : List (Fin n)} {f : OExpr S u v} {g : OExpr S u' v'}
    {r₁ r₂ : (ℕ → ℕ) → (ℕ → ℕ) → Prop} (hf : TypedSV I laws f r₁) (hg : TypedSV I laws g r₂)
    (hgF : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) g) :
    TypedSV I laws (SymPlGH.Evaluation.Odd.Record.Expr.tensor f g) fun q p =>
      r₁ q p ∧ r₂ (fun k => q (k + v.length)) (fun k => p (k + u.length)) := by
  intro ρ h
  show NodeSV laws (Bend.castExpr _ _ (SymPlGH.Evaluation.Odd.Record.Expr.tensor
    (LiftedLetters.typedImage I (leftLift T.σ v' ρ) f h.1) (LiftedLetters.typedImage I ρ g h.2))) _
  rw [nodeSV_castExpr]
  have key := nodeSV_tensor (hf (leftLift T.σ v' ρ) h.1) (hg ρ h.2) fun ℓ hc =>
    forced_topLabel _ (LiftedLetters.forced_typedImage I laws B hB1 ρ g h.2 hgF) ℓ hc
  simp only [LiftedLetters.length_word] at key
  exact key

omit hB1 in
/-- **A coupon retyped along its words** vanishes at every right lift when its typed coupons do. -/
theorem typedSV_castCoupon (k : Fin S.coupons) {u v : List (Fin n)} (h₂ : S.input k = u) (h₁ : S.output k = v)
    {rel : (ℕ → ℕ) → (ℕ → ℕ) → Prop}
    (hk : ∀ ρ, NodeSV laws (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k)) rel) :
    TypedSV I laws (castTarget h₁ (castSource h₂ (SymPlGH.Evaluation.Odd.Record.Expr.coupon k))) rel := by
  subst h₁ h₂
  intro ρ _
  show NodeSV laws (Bend.castExpr (I.input ρ k) (I.output ρ k)
    (SymPlGH.Evaluation.Odd.Record.Expr.coupon (I.coupon ρ k))) rel
  rw [nodeSV_castExpr]
  exact hk ρ

end Typed

/-! ## The typed gate folds -/

/-- **Positions on the diagonal of a gate fold**: the `k`-th far letter of the `n` letters of the word, before an inner
port of `m` letters, at the position of the `k`-th dual letter from the end. -/
def FoldDiag (n m : ℕ) (q : ℕ → ℕ) : Prop := ∀ k < n, q k = q (n + m + (n - 1 - k))

section Fold

variable {L : ExactFieldPresentation} {R₀ R : RecordDatum L} {H : Type} [Group H]
  {T : LiftedLetters R R₀.letters H}
  {mat : ∀ k, Matrix (WordIdx T.dim (R₀.signature.output k)) (WordIdx T.dim (R₀.signature.input k)) L.K}
  {I : T.CouponImage mat} {laws : R.Laws} (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1)
  (far dualL : Fin R₀.letters → Fin R₀.letters)
  (nextPort : Fin R₀.letters → List (Fin R₀.letters) → List (Fin R₀.letters))
  (gate : ∀ (a : Fin R₀.letters) (Q : List (Fin R₀.letters)),
    OExpr R₀.signature Q ([far a] ++ (nextPort a Q ++ [dualL a])))

/-- The stripped output has length twice the length of `W` plus the length of `Y`. -/
theorem length_stripOut (W Q Y : List (Fin R₀.letters)) :
    (stripOut far dualL nextPort W Q Y).length = W.length + Y.length + W.length := by
  rw [stripOut_eq]
  simp only [List.length_append, List.length_map, List.length_reverse]
  omega

include hB1 in
/-- **The typed gate fold of gates pairing their far and dual letters pairs its far and dual words** (Lemma 14.37): at
a port of a family closed under the passage to the next port, when every gate at such a port puts its
far letter and its dual letter at one position, the gate fold of a word puts its `k`-th far letter and its `k`-th dual
letter from the end at one position, at every right lift. -/
theorem typedSV_gateFold (leg : List (Fin R₀.letters) → Prop) (hleg : ∀ a P, leg P → leg (nextPort a P))
    (hgF : ∀ a Q, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (gate a Q)) :
    ∀ (W P : List (Fin R₀.letters)),
      (∀ a ∈ W, ∀ P', leg P' → TypedSV I laws (gate a P') fun q _ => q 0 = q (1 + (nextPort a P').length)) →
      leg P → TypedSV I laws (gateFold far dualL nextPort gate W P) fun q _ =>
        FoldDiag W.length (innerPort nextPort W P).length q
  | [], P, _, _ => (typedSV_id P).mono fun _ _ _ k hk => absurd hk (Nat.not_lt_zero k)
  | a :: W, P, hgate, hP => by
      have ih := typedSV_gateFold leg hleg hgF W (nextPort a P)
        (fun b hb => hgate b (List.mem_cons_of_mem a hb)) (hleg a P hP)
      have hF₂ : ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k)
          (SymPlGH.Evaluation.Odd.Record.Expr.tensor (gateFold far dualL nextPort gate W (nextPort a P))
            (SymPlGH.Evaluation.Odd.Record.Expr.id [dualL a])) :=
        ⟨forcedBy_gateFold far dualL nextPort gate hgF W (nextPort a P), trivial⟩
      have hT := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [far a])
        (typedSV_tensor B hB1 ih (typedSV_id (I := I) (laws := laws) [dualL a]) trivial) hF₂
      refine typedSV_comp (hgate a List.mem_cons_self P hP) hT fun q m p hqm hm => ?_
      obtain ⟨h₀, hW, hd⟩ := hqm
      have e0 : q 0 = m 0 := h₀ 0 (by simp)
      have e1 : q (0 + (stripOut far dualL nextPort W (nextPort a P)
          (innerPort nextPort W (nextPort a P))).length + 1) = m (0 + (nextPort a P).length + 1) := hd 0 (by simp)
      have hlen := length_stripOut far dualL nextPort W (nextPort a P) (innerPort nextPort W (nextPort a P))
      intro k hk
      change k < W.length + 1 at hk
      change q k = q (W.length + 1 + (innerPort nextPort W (nextPort a P)).length + (W.length + 1 - 1 - k))
      cases k with
      | zero =>
          rw [e0, hm]
          have e3 : 1 + (nextPort a P).length = 0 + (nextPort a P).length + 1 := by omega
          rw [e3, ← e1, hlen]
          congr 1
          omega
      | succ j =>
          have hj : j < W.length := by omega
          have e2 : q (j + 1) = q (W.length + (innerPort nextPort W (nextPort a P)).length + (W.length - 1 - j) + 1) :=
            hW j hj
          rw [e2]
          congr 1
          omega

/-- **The typed reader layer of a read gate is the reader layer of the typed words**, with their words. -/
theorem sigma_typedImage_gateReads (ρ : H) (A M B' : List (Fin R₀.letters))
    (h : Expr.Untwisted T.σ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (S := R₀.signature) A)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id M) (readsOn B')))) :
    (⟨_, _, LiftedLetters.typedImage I ρ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn A)
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id M) (readsOn B'))) h⟩ :
        Σ u v, OExpr R.signature u v) =
      ⟨_, _, SymPlGH.Evaluation.Odd.Record.Expr.tensor
        (readsOn (T.word A (leftLift T.σ A (leftLift T.σ (M ++ B') ρ))))
        (SymPlGH.Evaluation.Odd.Record.Expr.tensor
          (SymPlGH.Evaluation.Odd.Record.Expr.id (T.word M (leftLift T.σ M (leftLift T.σ B' ρ))))
          (readsOn (T.word B' (leftLift T.σ B' ρ))))⟩ := by
  refine (sigma_bendCastExpr _ _ _).trans (sigma_tensor ?_ ((sigma_bendCastExpr _ _ _).trans (sigma_tensor rfl ?_)))
  · rw [typedImage_readsOn]
  · rw [typedImage_readsOn]

include hB1 in
/-- **The typed read gate of gates pairing their far and dual letters vanishes off its diagonal**
(Lemmas 14.23 and 14.37), at every right lift: its typed gate fold pairs the far and the dual words,
so the typed reader layer reads
them on the diagonal of `ReadGateDiag` wherever the composite does not vanish. -/
theorem vanishNodes_typedReadFold (carries : Fin R.signature.coupons → Bool) (leg : List (Fin R₀.letters) → Prop)
    (hleg : ∀ a P, leg P → leg (nextPort a P))
    (hgF : ∀ a Q, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (gate a Q))
    (W Q : List (Fin R₀.letters))
    (hgate : ∀ a ∈ W, ∀ P, leg P → TypedSV I laws (gate a P) fun q _ => q 0 = q (1 + (nextPort a P).length))
    (hQ : leg Q) (ρ : H) (h : Expr.Untwisted T.σ (readFold far dualL nextPort gate W Q)) :
    Expr.VanishNodes laws carries (LiftedLetters.typedImage I ρ (readFold far dualL nextPort gate W Q) h) := by
  have hG := sigma_typedImage_gateReads (I := I) ρ (W.map far) (innerPort nextPort W Q) ((W.map dualL).reverse) h.2
  have hw := congrArg Sigma.fst hG
  show Expr.VanishNodes laws carries (SymPlGH.Evaluation.Odd.Record.Expr.comp
    (LiftedLetters.typedImage I ρ (castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q))
      (gateFold far dualL nextPort gate W Q)) h.1)
    (LiftedLetters.typedImage I ρ (SymPlGH.Evaluation.Odd.Record.Expr.tensor (readsOn (W.map far))
      (SymPlGH.Evaluation.Odd.Record.Expr.tensor (SymPlGH.Evaluation.Odd.Record.Expr.id (innerPort nextPort W Q))
        (readsOn (W.map dualL).reverse))) h.2))
  refine vanishNodes_of_sigma laws carries (sigma_comp (sigma_castTarget hw _).symm hG).symm ?_
  refine vanishNodes_readGate laws carries _ (by simp [LiftedLetters.length_word]) ?_ ?_
  · rw [readSlots_castTarget]
    exact readSlots_forced _ (LiftedLetters.forced_typedImage I laws B hB1 ρ _ h.1
      ((forcedBy_castTarget _ _).mpr (forcedBy_gateFold far dualL nextPort gate hgF W Q)))
  · rw [nodeSV_castTarget]
    have hF := typedSV_gateFold B hB1 far dualL nextPort gate leg hleg hgF W Q hgate hQ
    have hF' := (typedSV_castTarget (stripOut_eq far dualL nextPort W Q (innerPort nextPort W Q)) _).mpr hF ρ h.1
    refine hF'.mono fun q p hq k hk => ?_
    simp only [LiftedLetters.length_word, List.length_map] at hk ⊢
    exact hq k hk

end Fold

/-! ## The typed gates of a letter -/

section Shapes

variable {L : ExactFieldPresentation} {R : RecordDatum L} {n : ℕ} {H : Type} [Group H]
  {T : LiftedLetters R n H} {S : CouponSignature n}
  {mat : ∀ k, Matrix (WordIdx T.dim (S.output k)) (WordIdx T.dim (S.input k)) L.K} {I : T.CouponImage mat}
  {laws : R.Laws} (B : H → Matrix R.Reg R.Reg L.K) (hB1 : B 1 = 1)
  {lo : Letter → Fin n} {A : ℕ}
  {rot : ∀ z : Letter, OExpr S [lo z, lo (A, true)] [lo (A, true), lo z]}
  {cup : ∀ b : Letter, OExpr S [] [lo b, lo (dualLetter b)]}
  {cap : ∀ b : Letter, OExpr S [lo (dualLetter b), lo b] []}
  (hrotF : ∀ z, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (rot z))
  (hcupF : ∀ b, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (cup b))
  (hcapF : ∀ b, ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (cap b))
  (hcup : ∀ b, TypedSV I laws (cup b) fun q _ => q 0 = q 1)
  (hcap : ∀ b, TypedSV I laws (cap b) fun _ p => p 0 = p 1)

include hB1 hrotF hcup in
/-- **The typed leg of a strip carries the cup of its letter** (Lemma 14.37): the letter and its dual leave the typed
leg
`[Aᵛ] → [y, Aᵛ, yᵛ]` at one position, the rail passing the dual letter at its position. -/
theorem typedSV_legMid (y : Letter) (hrot : TypedSV I laws (rot (dualLetter y)) fun q p => q 1 = p 0) :
    TypedSV I laws (legMid lo A rot cup y) fun q _ => q 0 = q 2 := by
  unfold legMid
  refine typedSV_comp (typedSV_tensor B hB1 (hcup y) (typedSV_id _) trivial)
    (typedSV_tensor B hB1 (typedSV_id _) hrot (hrotF _)) fun q m p h₂ h₁ => ?_
  have a : q 0 = m 0 := h₂.1 0 (by simp)
  have b : q (1 + 1) = m (0 + 1) := h₂.2
  rw [a, h₁.1]
  exact b.symm

include hB1 hrotF hcapF hcup hcap in
/-- **The typed passage of the left rail carries its letter** (Lemma 14.37): the letter leaves `[Aᵛ, y] → [y, Aᵛ]` at
the
position it enters, through the cup and the cap of the letter and the rail passing the dual letter. -/
theorem typedSV_leftPass (y : Letter) (hrot : TypedSV I laws (rot (dualLetter y)) fun q p => q 1 = p 0) :
    TypedSV I laws (leftPass lo A rot cup cap y) fun q p => q 0 = p 1 := by
  unfold leftPass
  have s₁ := typedSV_tensor B hB1 (hcup y) (typedSV_id (I := I) (laws := laws) [lo (A, true), lo y]) trivial
  have s₂ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo y])
    (typedSV_tensor B hB1 hrot (typedSV_id (I := I) (laws := laws) [lo y]) trivial) ⟨hrotF _, trivial⟩
  have s₃ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo y, lo (A, true)]) (hcap y) (hcapF y)
  refine typedSV_comp s₁ (typedSV_comp (r := fun q m => q 0 = m 0 ∧ m 1 = m 3) s₂ s₃ fun q m p h₃ h₂ => ?_)
    fun q m p h h₁ => ?_
  · have a : q 0 = m 0 := h₃.1 0 (by simp)
    have b : m (0 + 2) = m (1 + 2) := h₃.2
    have c : m 0 = p 0 := h₂.1 0 (by simp)
    have d : m (1 + 1) = p (0 + 1) := h₂.2.1
    have e : m (0 + 2 + 1) = p (0 + 2 + 1) := h₂.2.2 0 (by simp)
    exact ⟨a.trans c, d.symm.trans (b.trans e)⟩
  · have a : m (1 + 2) = p (1 + 0) := h₁.2 1 (by simp)
    rw [h.1, h₁.1, h.2]
    exact a

include hcup in
/-- The dual cup vanishes typed off the diagonal of its target selection. -/
theorem typedSV_cupDual (y : Letter) : TypedSV I laws (cupDual lo cup y) fun q _ => q 0 = q 1 := by
  unfold cupDual
  exact (typedSV_castTarget _ _).mpr (hcup _)

include hcap in
/-- The dual cap vanishes typed off the diagonal of its source selection. -/
theorem typedSV_capDual (y : Letter) : TypedSV I laws (capDual lo cap y) fun _ p => p 0 = p 1 := by
  unfold capDual
  exact (typedSV_castSource _ _).mpr (hcap _)

include hcapF in
/-- The dual cap is forced by the natural lifts. -/
theorem forcedBy_capDual (y : Letter) :
    ForcedBy (fun k => ∀ ρ, R.LiftNatural laws T.dim T.σ (T.passage laws) mat B ρ k) (capDual lo cap y) := by
  unfold capDual
  exact (forcedBy_castSource _ _).mpr (hcapF _)

include hB1 hrotF hcapF hcup hcap in
/-- **The typed passage of the dual rail bent along a letter carries the dual letter** (Lemma 14.37): the dual letter
leaves `[Aᵛ, yᵛ] → [yᵛ, Aᵛ]` at the position it enters. -/
theorem typedSV_rotSnake (y : Letter) (hrot : TypedSV I laws (rot y) fun q p => q 1 = p 0) :
    TypedSV I laws (rotSnake lo A rot cup cap y) fun q p => q 0 = p 1 := by
  unfold rotSnake
  have s₁ := typedSV_tensor B hB1 (typedSV_cupDual hcup y)
    (typedSV_id (I := I) (laws := laws) [lo (A, true), lo (dualLetter y)]) trivial
  have s₂ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo (dualLetter y)])
    (typedSV_tensor B hB1 hrot (typedSV_id (I := I) (laws := laws) [lo (dualLetter y)]) trivial) ⟨hrotF _, trivial⟩
  have s₃ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo (dualLetter y), lo (A, true)])
    (typedSV_capDual hcap y) (forcedBy_capDual B hcapF y)
  refine typedSV_comp s₁ (typedSV_comp (r := fun q m => q 0 = m 0 ∧ m 1 = m 3) s₂ s₃ fun q m p h₃ h₂ => ?_)
    fun q m p h h₁ => ?_
  · have a : q 0 = m 0 := h₃.1 0 (by simp)
    have b : m (0 + 2) = m (1 + 2) := h₃.2
    have c : m 0 = p 0 := h₂.1 0 (by simp)
    have d : m (1 + 1) = p (0 + 1) := h₂.2.1
    have e : m (0 + 2 + 1) = p (0 + 2 + 1) := h₂.2.2 0 (by simp)
    exact ⟨a.trans c, d.symm.trans (b.trans e)⟩
  · have a : m (1 + 2) = p (1 + 0) := h₁.2 1 (by simp)
    rw [h.1, h₁.1, h.2]
    exact a

include hB1 hrotF hcupF hcapF hcup hcap in
/-- **The typed passage of the right rail carries the dual letter** (Lemma 14.37): the dual letter leaves
`[yᵛ, A] → [A, yᵛ]` at the position it enters, through the bent passage of the dual rail. -/
theorem typedSV_rightPass (y : Letter) (hrot : TypedSV I laws (rot y) fun q p => q 1 = p 0) :
    TypedSV I laws (rightPass lo A rot cup cap y) fun q p => q 1 = p 0 := by
  unfold rightPass
  have s₁ := typedSV_tensor B hB1 (typedSV_true (I := I) (laws := laws) (cup (A, false)))
    (typedSV_id (I := I) (laws := laws) [lo (dualLetter y), lo (A, false)]) trivial
  have s₂ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo (A, false)])
    (typedSV_tensor B hB1 (typedSV_rotSnake B hB1 hrotF hcapF hcup hcap y hrot)
      (typedSV_id (I := I) (laws := laws) [lo (A, false)]) trivial)
    ⟨forcedBy_rotSnake hrotF hcupF hcapF y, trivial⟩
  have s₃ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo (A, false), lo (dualLetter y)])
    (typedSV_true (I := I) (laws := laws) (cap (A, false))) (hcapF _)
  refine typedSV_comp s₁ (typedSV_comp (r := fun q m => q 1 = m 2) s₂ s₃ fun q m p h₃ h₂ => ?_)
    fun q m p h h₁ => ?_
  · have a : q 1 = m 1 := h₃.1 1 (by simp)
    have b : m (0 + 1) = p (1 + 1) := h₂.2.1
    exact a.trans b
  · have a : m (0 + 2) = p (0 + 0) := h₁.2 0 (by simp)
    rw [h]
    exact a

include hB1 hrotF hcupF hcapF hcup hcap in
/-- **The typed gate of a letter pairs its letter with its dual letter** (Lemma 14.37): the letter and its dual
leave the typed gate `[Aᵛ, Aᵛ, A] → [y, Aᵛ, Aᵛ, A, yᵛ]` at one position, created by the cup of the leg and carried by
the passages of the two rails. -/
theorem typedSV_gateY (y : Letter) (hrotY : TypedSV I laws (rot y) fun q p => q 1 = p 0)
    (hrotD : TypedSV I laws (rot (dualLetter y)) fun q p => q 1 = p 0) :
    TypedSV I laws (gateY lo A rot cup cap y) fun q _ => q 0 = q 4 := by
  unfold gateY
  have s₁ := typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo (A, true)])
    (typedSV_tensor B hB1 (typedSV_legMid B hB1 hrotF hcup y hrotD)
      (typedSV_id (I := I) (laws := laws) [lo (A, false)]) trivial)
    ⟨forcedBy_legMid hrotF hcupF y, trivial⟩
  have s₂ := typedSV_tensor B hB1 (typedSV_leftPass B hB1 hrotF hcapF hcup hcap y hrotD)
    (typedSV_tensor B hB1 (typedSV_id (I := I) (laws := laws) [lo (A, true)])
      (typedSV_rightPass B hB1 hrotF hcupF hcapF hcup hcap y hrotY) (forcedBy_rightPass hrotF hcupF hcapF y))
    ⟨trivial, forcedBy_rightPass hrotF hcupF hcapF y⟩
  refine typedSV_comp s₁ s₂ fun q m p h₂ h₁ => ?_
  have a : q 0 = m 1 := h₂.1
  have b : q (1 + 1 + 2) = m (0 + 1 + 2) := h₂.2.2
  have c : m (0 + 1) = m (2 + 1) := h₁.2.1
  rw [a]
  exact c.trans b.symm

end Shapes

end SymPlGH.Record.Direct
