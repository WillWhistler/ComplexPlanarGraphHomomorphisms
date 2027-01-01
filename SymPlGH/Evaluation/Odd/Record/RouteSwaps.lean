module

public import SymPlGH.Evaluation.Odd.Record.PhaseFacts
public import SymPlGH.Evaluation.Odd.Record.MoveLeftPassage
public import SymPlGH.Evaluation.Odd.Record.Wire.WireFactor

/-!
# The routing of a placement as adjacent exchanges

See Section 15.

The routing map of a placement (`routeMor`) carries the letters of the target word to the front one after the other by
`moveLeft`, each `moveLeft` a cabling of symmetries of adjacent letters. Here the exchange of the letters at the
positions `j, j + 1` of a word (`CombExt.swapAt`) and its actual neutral map (`swapN`: the cabled symmetry of the two
letters tensored with the identities of the other letters), the words and the composite maps along a list of
positions (`CombExt.swapsWord`, `swapsN`), and:

* `swapsN_append_heq`, `swapsN_cons_map_heq`: the composite along a concatenation, and along positions shifted by one;
* `moveLeft_heq_swapsN`: `moveLeft` carrying a letter past `q` letters is the composite of the exchanges at
  `q - 1, …, 1, 0` (`CombExt.mlPos`);
* `routeMor_heq_swapsN`: **the routing map of a placement is the composite of the exchanges at the positions
  `routePos`**, which carry the source word to the target word.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH SymPlGH.Statement
open RecordDatum
open scoped BigOperators

namespace CombExt

variable {α : Type}

/-- **The exchange of the letters at the positions `j` and `j + 1`** of a word (the word itself if `j + 1` is not a
position). -/
def swapAt : List α → ℕ → List α
  | w, 0 => match w with
    | x :: y :: Q => y :: x :: Q
    | w => w
  | [], _ + 1 => []
  | b :: w, j + 1 => b :: swapAt w j

/-- Swapping at a position keeps the length. -/
theorem length_swapAt : ∀ (w : List α) (j : ℕ), (swapAt w j).length = w.length
  | [], 0 => rfl
  | [_], 0 => rfl
  | _ :: _ :: _, 0 => rfl
  | [], _ + 1 => rfl
  | _ :: w, j + 1 => by
    show (swapAt w j).length + 1 = w.length + 1
    rw [length_swapAt w j]

/-- **The word after the exchanges** at a list of positions, in order. -/
def swapsWord : List α → List ℕ → List α
  | w, [] => w
  | w, j :: js => swapsWord (swapAt w j) js

/-- Performing `js₁ ++ js₂` is performing `js₁`, then `js₂`. -/
theorem swapsWord_append : ∀ (w : List α) (js₁ js₂ : List ℕ),
    swapsWord w (js₁ ++ js₂) = swapsWord (swapsWord w js₁) js₂
  | _, [], _ => rfl
  | w, j :: js₁, js₂ => swapsWord_append (swapAt w j) js₁ js₂

/-- Swaps shifted by one act on the tail of `b :: w`. -/
theorem swapsWord_cons_map (b : α) : ∀ (w : List α) (js : List ℕ),
    swapsWord (b :: w) (js.map (· + 1)) = b :: swapsWord w js
  | _, [] => rfl
  | w, j :: js => swapsWord_cons_map b (swapAt w j) js

/-- A sequence of swaps keeps the length. -/
theorem length_swapsWord : ∀ (w : List α) (js : List ℕ), (swapsWord w js).length = w.length
  | _, [] => rfl
  | w, j :: js => by rw [swapsWord, length_swapsWord (swapAt w j) js, length_swapAt]

/-- **The positions carrying the letter at the position `q` to the front**: `q - 1, …, 1, 0`. -/
def mlPos : ℕ → List ℕ
  | 0 => []
  | q + 1 => (mlPos q).map (· + 1) ++ [0]

/-- The moved positions of the length of `A` bring `a` from after `A` to the front. -/
theorem swapsWord_mlPos (a : α) : ∀ (A B : List α), swapsWord (A ++ a :: B) (mlPos A.length) = a :: (A ++ B)
  | [], _ => rfl
  | b :: A, B => by
    rw [List.length_cons, mlPos, swapsWord_append, List.cons_append, swapsWord_cons_map, swapsWord_mlPos a A B]
    rfl

end CombExt

namespace VerificationData
open VerShared (word_split)

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)

/-- The exchange at the first two positions of a word, as an actual neutral map. -/
def swapN0 : ∀ w : List (Fin V.pieces), V.NMor w (CombExt.swapAt w 0)
  | [] => NMor.id V []
  | [x] => NMor.id V [x]
  | x :: y :: Q => (NMor.symm V x y).tensor (NMor.id V Q)

/-- **The exchange of the letters at the positions `j, j + 1`** of a word, as an actual neutral map: the cabled
symmetry of the two letters tensored with the identities of the other letters (the identity if `j + 1` is not a
position). -/
def swapN : ∀ (w : List (Fin V.pieces)) (j : ℕ), V.NMor w (CombExt.swapAt w j)
  | w, 0 => V.swapN0 w
  | [], _ + 1 => NMor.id V []
  | b :: w, j + 1 => (NMor.id V [b]).tensor (swapN w j)

/-- **The composite of the exchanges** at a list of positions, in order. -/
def swapsN : ∀ (w : List (Fin V.pieces)) (js : List ℕ), V.NMor w (CombExt.swapsWord w js)
  | w, [] => NMor.id V w
  | w, j :: js => (swapsN (CombExt.swapAt w j) js).comp (V.swapN w j)

variable {V}

/-- Composition of neutral maps respects heterogeneous equality. -/
theorem NMor.heq_comp {U U' W W' X X' : List (Fin V.pieces)} (hU : U = U') (hW : W = W') (hX : X = X')
    {g : V.NMor W X} {g' : V.NMor W' X'} {f : V.NMor U W} {f' : V.NMor U' W'} (hg : HEq g g') (hf : HEq f f') :
    HEq (g.comp f) (g'.comp f') := by
  subst hU hW hX
  rw [eq_of_heq hg, eq_of_heq hf]

/-- The tensor product of neutral maps respects heterogeneous equality. -/
theorem NMor.heq_tensor {U U' W W' P P' Q Q' : List (Fin V.pieces)} (hU : U = U') (hW : W = W') (hP : P = P')
    (hQ : Q = Q') {f : V.NMor U W} {f' : V.NMor U' W'} {g : V.NMor P Q} {g' : V.NMor P' Q'} (hf : HEq f f')
    (hg : HEq g g') : HEq (f.tensor g) (f'.tensor g') := by
  subst hU hW hP hQ
  rw [eq_of_heq hf, eq_of_heq hg]

/-- The swap sequences of equal words are heterogeneously equal. -/
theorem swapsN_heq_of_eq {w w' : List (Fin V.pieces)} (h : w = w') (js : List ℕ) :
    HEq (V.swapsN w js) (V.swapsN w' js) := by
  subst h
  rfl

/-- Composition of neutral maps is associative. -/
theorem NMor.comp_assoc {U W X Y : List (Fin V.pieces)} (h : V.NMor X Y) (g : V.NMor W X) (f : V.NMor U W) :
    (h.comp g).comp f = h.comp (g.comp f) :=
  Subtype.ext (ocomp_assoc laws h.1 g.1 f.1).symm

/-- **The composite along a concatenation of position lists** is the composite of the composites. -/
theorem swapsN_append_heq : ∀ (w : List (Fin V.pieces)) (js₁ js₂ : List ℕ),
    HEq (V.swapsN w (js₁ ++ js₂)) ((V.swapsN (CombExt.swapsWord w js₁) js₂).comp (V.swapsN w js₁))
  | w, [], js₂ => heq_of_eq (NMor.comp_id V _ _ _).symm
  | w, j :: js₁, js₂ => by
    have ih := swapsN_append_heq (CombExt.swapAt w j) js₁ js₂
    show HEq ((V.swapsN (CombExt.swapAt w j) (js₁ ++ js₂)).comp (V.swapN w j))
      ((V.swapsN (CombExt.swapsWord (CombExt.swapAt w j) js₁) js₂).comp
        ((V.swapsN (CombExt.swapAt w j) js₁).comp (V.swapN w j)))
    refine (NMor.heq_comp rfl rfl (CombExt.swapsWord_append _ js₁ js₂) ih HEq.rfl).trans ?_
    exact heq_of_eq (NMor.comp_assoc _ _ _)

/-- **The composite along positions shifted by one** is the composite of the tail tensored with the identity of the
first letter. -/
theorem swapsN_cons_map_heq (b : Fin V.pieces) : ∀ (w : List (Fin V.pieces)) (js : List ℕ),
    HEq (V.swapsN (b :: w) (js.map (· + 1))) ((NMor.id V [b]).tensor (V.swapsN w js))
  | w, [] => heq_of_eq (NMor.id_tensor_id V [b] w).symm
  | w, j :: js => by
    have ih := swapsN_cons_map_heq b (CombExt.swapAt w j) js
    show HEq ((V.swapsN (b :: CombExt.swapAt w j) (js.map (· + 1))).comp ((NMor.id V [b]).tensor (V.swapN w j)))
      ((NMor.id V [b]).tensor ((V.swapsN (CombExt.swapAt w j) js).comp (V.swapN w j)))
    refine (NMor.heq_comp rfl rfl (CombExt.swapsWord_cons_map b _ js) ih HEq.rfl).trans ?_
    exact heq_of_eq (NMor.id_tensor_comp (V := V) [b] _ _).symm

/-- **`moveLeft` is the composite of the exchanges at the positions `q - 1, …, 1, 0`.** -/
theorem moveLeft_heq_swapsN (a : Fin V.pieces) : ∀ (A B : List (Fin V.pieces)),
    HEq (NMor.moveLeft V a A B) (V.swapsN (A ++ a :: B) (CombExt.mlPos A.length))
  | [], B => HEq.rfl
  | b :: A, B => by
    have ih := moveLeft_heq_swapsN a A B
    have h1 : CombExt.swapsWord (b :: (A ++ a :: B)) ((CombExt.mlPos A.length).map (· + 1)) =
        b :: a :: (A ++ B) := by
      rw [CombExt.swapsWord_cons_map, CombExt.swapsWord_mlPos]
    have h2 : a :: b :: (A ++ B) =
        CombExt.swapsWord (CombExt.swapsWord (b :: (A ++ a :: B)) ((CombExt.mlPos A.length).map (· + 1))) [0] := by
      rw [h1]
      rfl
    show HEq (((NMor.symm V b a).tensor (NMor.id V (A ++ B))).comp ((NMor.id V [b]).tensor (NMor.moveLeft V a A B)))
      (V.swapsN (b :: (A ++ a :: B)) ((CombExt.mlPos A.length).map (· + 1) ++ [0]))
    refine HEq.trans ?_ (V.swapsN_append_heq (b :: (A ++ a :: B)) _ [0]).symm
    refine NMor.heq_comp rfl h1.symm h2 ?_ ?_
    · have e : ∀ (P : List (Fin V.pieces)) (hP : P = b :: a :: (A ++ B)),
          HEq ((NMor.symm V b a).tensor (NMor.id V (A ++ B))) (V.swapsN P [0]) := by
        intro P hP
        subst hP
        exact heq_of_eq (NMor.id_comp V _ _ _).symm
      exact e _ h1
    · exact (NMor.heq_tensor rfl rfl rfl (CombExt.swapsWord_mlPos a A B).symm HEq.rfl ih).trans
        (V.swapsN_cons_map_heq b (A ++ a :: B) (CombExt.mlPos A.length)).symm

end VerificationData

namespace VerShared

variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerShared R laws)
variable {V}

/-- **The positions of the exchanges of a routing map**: carry the letter at `q` to the front, then route the rest
behind it. -/
def routePos : List (Fin V.pieces) → List (Fin V.pieces) → List ℕ → List ℕ
  | W, _ :: U, q :: ord =>
      CombExt.mlPos q ++ (routePos (W.take q ++ W.drop (q + 1)) U
        (ord.map fun r => if r < q then r else r - 1)).map (· + 1)
  | _, _, _ => []

end VerShared

namespace VerificationData
open VerShared (routePos)

open VerShared (word_split)
variable {L : ExactFieldPresentation} {R : RecordDatum L} {laws : R.Laws} (V : VerificationData R laws)
variable {V}

/-- **The routing map of a placement is the composite of the exchanges at the positions `routePos`** (Lemma 15.24: at
most `O(N²)` exchanges suffice for each sorting or repositioning), which carry the source word to the target word. -/
theorem routeMor_heq_swapsN : ∀ (W U : List (Fin V.pieces)) (ord : List ℕ) (φ : V.NMor W U),
    V.routeMor W U ord = some φ →
      CombExt.swapsWord W (routePos (V := V.toShared) W U ord) = U ∧
        HEq φ (V.swapsN W (routePos (V := V.toShared) W U ord))
  | W, [], [], φ, h => by
    unfold routeMor at h
    split_ifs at h with hW
    subst hW
    cases h
    exact ⟨rfl, heq_of_eq rfl⟩
  | W, u :: U, q :: ord, φ, h => by
    unfold routeMor at h
    split_ifs at h with hq
    change Option.map _ (V.routeMor (W.take q ++ W.drop (q + 1)) U
      (ord.map fun r => if r < q then r else r - 1)) = some φ at h
    obtain ⟨φ', hφ', rfl⟩ := Option.map_eq_some_iff.mp h
    obtain ⟨hU', hφ''⟩ := routeMor_heq_swapsN _ U _ φ' hφ'
    have hu : W[q] = u := by
      have h2 := hq.2
      rw [List.getElem?_eq_getElem hq.1] at h2
      exact Option.some.inj h2
    have hsplit : W = W.take q ++ u :: W.drop (q + 1) := word_split W q u hq.1 hu
    have hlen : (W.take q).length = q := List.length_take_of_le (by omega)
    have hml : CombExt.swapsWord W (CombExt.mlPos q) = u :: (W.take q ++ W.drop (q + 1)) := by
      have h0 := CombExt.swapsWord_mlPos u (W.take q) (W.drop (q + 1))
      rw [hlen, ← hsplit] at h0
      exact h0
    have hfin : CombExt.swapsWord (CombExt.swapsWord W (CombExt.mlPos q))
        ((routePos (V := V.toShared) (W.take q ++ W.drop (q + 1)) U (ord.map fun r => if r < q then r else r - 1)).map
          (· + 1)) = u :: U := by
      rw [hml, CombExt.swapsWord_cons_map, hU']
    refine ⟨?_, ?_⟩
    · show CombExt.swapsWord W (CombExt.mlPos q ++ _) = u :: U
      rw [CombExt.swapsWord_append, hfin]
    · show HEq _ (V.swapsN W (CombExt.mlPos q ++ _))
      refine HEq.trans ?_ (V.swapsN_append_heq W _ _).symm
      refine NMor.heq_comp rfl hml.symm hfin.symm ?_ ?_
      · exact ((NMor.heq_tensor rfl rfl rfl hU'.symm HEq.rfl hφ'').trans (V.swapsN_cons_map_heq u _ _).symm).trans
          (swapsN_heq_of_eq hml.symm _)
      · have e : ∀ (W₀ : List (Fin V.pieces)) (hW₀ : W₀ = W.take q ++ u :: W.drop (q + 1)),
            HEq (NMor.castSrc V hW₀ (NMor.moveLeft V u (W.take q) (W.drop (q + 1))))
              (V.swapsN W₀ (CombExt.mlPos q)) := by
          intro W₀ hW₀
          subst hW₀
          have hm := moveLeft_heq_swapsN (V := V) u (W.take q) (W.drop (q + 1))
          rw [hlen] at hm
          exact hm
        exact e W hsplit
  | _, [], _ :: _, φ, h => by unfold routeMor at h; cases h
  | _, _ :: _, [], φ, h => by unfold routeMor at h; cases h

end VerificationData

end SymPlGH.Evaluation.Odd.Record
