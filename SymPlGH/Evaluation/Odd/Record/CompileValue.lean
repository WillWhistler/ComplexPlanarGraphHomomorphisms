module

public import SymPlGH.Evaluation.Odd.Record.Compile

/-!
# The value of the expanded diagram along the walk

Lemma 15.7, vertex expansion: each split sends `e_x` to `e_x ⊗ e_x`, and induction on the walk
leaves one free colour per vertex; on a tuple of incident colours the tree value is zero unless all
colours agree, and then it is `g_v` at their common colour; each edge carries `q^{-1/2} H`.

Each layer of `Compile.lean` acts on a state represented by a sum over colourings
(`sumForm`): a split of the carrier duplicates the vertex of a leg whatever the charges
(`represents_nodeAt`, `represents_fieldNodeAt`), a field effect or a counit removes a leg and
multiplies the weight by the field at its colour (`represents_effect`, `represents_counitAt`),
the edge map passes the leg to a new vertex with the weight `q^{-1/2} H` (`represents_edgeAt`).
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open SymPlGH.TwoSorted
open SymPlGH.Geometry
open scoped BigOperators

variable {L : ExactFieldPresentation}

namespace ExpansionTable

variable {R : RecordDatum L} {q : ℕ} {Pr : Presentation q q} {Res : ResiduePalette Pr} {N : ℕ} [NeZero N]
  {embed : Pr.field.K →+* L.K}
variable (T : ExpansionTable R Pr Res N embed) {root : L.K} (TL : T.Laws root)

/-- The copy on colours. -/
def gNode : List (Fin q) → List (Fin q) → L.K := fun out inp => if out = inp ++ inp then 1 else 0

/-- A one-leg effect on colours. -/
def gEff (h : Fin q → L.K) : List (Fin q) → List (Fin q) → L.K := fun _ inp =>
  match inp with
  | [x] => h x
  | _ => 0

/-- The edge map on colours. -/
def gEdge (s : Bool) : List (Fin q) → List (Fin q) → L.K := fun out inp =>
  match out, inp with
  | [y], [x] => T.invRoot * embed (blockAt Pr s x y)
  | _, _ => 0

include TL in
/-- The matrix of a node coupon. -/
theorem node_coupon (s : Bool) (a b : Degree N) :
    ∀ (hu : ∀ c ∈ R.couponIn (T.node s a b), R.letterDim c = q)
      (hv : ∀ c ∈ R.couponOut (T.node s a b), R.letterDim c = q) yv z,
      R.coupon (T.node s a b) yv z = gNode (colours _ hv yv) (colours _ hu z) := by
  refine R.coupon_colours _ (T.node_in s a b) (T.node_out s a b) gNode ?_
  rintro hu hv ⟨y, z, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  rw [TL.node s a b y z x]
  have hc : colours [T.legLetter s a, T.legLetter s b] hv (y, z, ()) =
      [Fin.cast (T.legDim s a) y, Fin.cast (T.legDim s b) z] := rfl
  have hc' : colours [T.legLetter s (Degree.canon (a.charge + b.charge))] hu (x, ()) =
      [Fin.cast (T.legDim s (Degree.canon (a.charge + b.charge))) x] := rfl
  rw [hc, hc']
  simp [gNode, colour, Fin.ext_iff]

include TL in
/-- The matrix of a counit coupon. -/
theorem counit_coupon (s : Bool) (k : ZMod N) :
    ∀ (hu : ∀ c ∈ R.couponIn (T.counit s k), R.letterDim c = q)
      (hv : ∀ c ∈ R.couponOut (T.counit s k), R.letterDim c = q) yv z,
      R.coupon (T.counit s k) yv z = gEff (fun _ => 1) (colours _ hv yv) (colours _ hu z) := by
  refine R.coupon_colours _ (T.counit_in s k) (T.counit_out s k) _ ?_
  rintro _ _ ⟨⟩ ⟨x, ⟨⟩⟩
  exact TL.counit s k x

include TL in
/-- The matrix of a field coupon. -/
theorem field_coupon (s : Bool) (j : Fin (shoreFields Pr s).length) :
    ∀ (hu : ∀ c ∈ R.couponIn (T.fieldEffect s j), R.letterDim c = q)
      (hv : ∀ c ∈ R.couponOut (T.fieldEffect s j), R.letterDim c = q) yv z,
      R.coupon (T.fieldEffect s j) yv z =
        gEff (fun x => embed ((shoreFields Pr s).get j x)) (colours _ hv yv) (colours _ hu z) := by
  refine R.coupon_colours _ (T.fieldEffect_in s j) (T.fieldEffect_out s j) _ ?_
  rintro _ _ ⟨⟩ ⟨x, ⟨⟩⟩
  exact TL.fieldEffect s j x

include TL in
/-- The matrix of an edge coupon. -/
theorem edge_coupon (s : Bool) :
    ∀ (hu : ∀ c ∈ R.couponIn (T.edgeMap s), R.letterDim c = q)
      (hv : ∀ c ∈ R.couponOut (T.edgeMap s), R.letterDim c = q) yv z,
      R.coupon (T.edgeMap s) yv z = T.gEdge s (colours _ hv yv) (colours _ hu z) := by
  refine R.coupon_colours _ (T.edgeMap_in s) (T.edgeMap_out s) _ ?_
  rintro _ _ ⟨y, ⟨⟩⟩ ⟨x, ⟨⟩⟩
  exact TL.edgeMap s y x

/-- A layer whose value on colours is `F'` on lists of the new length. -/
theorem represents_grow (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (v : List (LegLabel N)) (hout : R.couponOut k = T.legs v)
    (hp : B.1[p]? = some ℓ) (F F' : List (Fin q) → L.K) (hB : Represents R.signatureMat B.2 F)
    (G : List (Fin q) → List (Fin q) → L.K)
    (hG : ∀ (hu : ∀ c ∈ R.couponIn k, R.letterDim c = q)
      (hv : ∀ c ∈ R.couponOut k, R.letterDim c = q) yv z,
      R.coupon k yv z = G (colours _ hv yv) (colours _ hu z))
    (hF : ∀ cs : List (Fin q), cs.length = p + v.length + (B.1.length - (p + 1)) →
      insertValue p 1 v.length G F cs = F' cs) :
    Represents R.signatureMat (T.growAt B p ℓ k hin v hout).2 F' := by
  have h := T.represents_growAt B p ℓ k hin v hout F hB G
    (R.couponMatrix_colours k hin hout G hG)
  rw [ite_of_pos hp] at h
  apply represents_congr _ h
  intro cs hcs
  apply hF
  have hlt : p < B.1.length := (List.getElem?_eq_some_iff.mp hp).1
  rw [hcs]
  unfold growAt
  rw [dite_of_pos hp]
  simp [legs]
  omega

variable [NeZero q]

include TL in
/-- A node step keeps the representation of the value. -/
theorem represents_nodeAt (B : T.Build) (p : ℕ) (s : Bool) (A Bl : List ℕ) (i : ℕ) {M : ℕ}
    (W : (Fin M → Fin q) → L.K) (hA : A.length = p) (hp : B.1[p]? = some (s, Degree.canon (chargeAt B.1 p)))
    (hlen : B.1.length = p + 1 + Bl.length)
    (hB : Represents R.signatureMat B.2 (sumForm (A ++ [i] ++ Bl) W)) :
    Represents R.signatureMat (T.nodeAt B p s).2 (sumForm (A ++ [i, i] ++ Bl) W) :=
  T.represents_grow B p _ _ _ _ _ hp _ _ hB gNode (T.node_coupon TL s _ _) (fun cs hcs =>
    insertValue_node p A Bl i hA gNode (fun out x => rfl) W cs (by simp at hcs; omega))

include TL in
/-- A field node step keeps the representation of the value. -/
theorem represents_fieldNodeAt (B : T.Build) (p : ℕ) (s : Bool) (j : Fin (shoreFields Pr s).length)
    (A Bl : List ℕ) (i : ℕ) {M : ℕ}
    (W : (Fin M → Fin q) → L.K) (hA : A.length = p) (hp : B.1[p]? = some (s, Degree.canon (chargeAt B.1 p)))
    (hlen : B.1.length = p + 1 + Bl.length)
    (hB : Represents R.signatureMat B.2 (sumForm (A ++ [i] ++ Bl) W)) :
    Represents R.signatureMat (T.fieldNodeAt B p s j).2 (sumForm (A ++ [i, i] ++ Bl) W) :=
  T.represents_grow B p _ _ _ _ _ hp _ _ hB gNode (T.node_coupon TL s _ _) (fun cs hcs =>
    insertValue_node p A Bl i hA gNode (fun out x => rfl) W cs (by simp at hcs; omega))

/-- A growth keeps the representation of the value. -/
theorem represents_effect (B : T.Build) (p : ℕ) (ℓ : LegLabel N) (k : Fin R.coupons)
    (hin : R.couponIn k = [T.letter ℓ]) (hout : R.couponOut k = T.legs [])
    (h : Fin q → L.K)
    (hlaw : ∀ (hu : ∀ c ∈ R.couponIn k, R.letterDim c = q)
      (hv : ∀ c ∈ R.couponOut k, R.letterDim c = q) yv z,
      R.coupon k yv z = gEff h (colours _ hv yv) (colours _ hu z))
    (A Bl : List ℕ) (i : ℕ) {M : ℕ} (W : (Fin M → Fin q) → L.K) (hA : A.length = p)
    (hp : B.1[p]? = some ℓ) (hlen : B.1.length = p + 1 + Bl.length)
    (hB : Represents R.signatureMat B.2 (sumForm (A ++ [i] ++ Bl) W)) :
    Represents R.signatureMat (T.growAt B p ℓ k hin [] hout).2
      (sumForm (A ++ Bl) (fun c => h (extend c i) * W c)) :=
  T.represents_grow B p ℓ k hin [] hout hp _ _ hB (gEff h) hlaw (fun cs hcs =>
    insertValue_effect p A Bl i hA (gEff h) h (fun x => rfl) W cs (by simp at hcs; omega))

include TL in
/-- A counit step keeps the representation of the value. -/
theorem represents_counitAt (B : T.Build) (p : ℕ) (s : Bool) (A Bl : List ℕ) (i : ℕ) {M : ℕ}
    (W : (Fin M → Fin q) → L.K) (hA : A.length = p) (hp : B.1[p]? = some (s, Degree.canon (chargeAt B.1 p)))
    (hc : (Res.shoreOrder s : ZMod N) * counitIndex Res s (chargeAt B.1 p) = chargeAt B.1 p)
    (hlen : B.1.length = p + 1 + Bl.length)
    (hB : Represents R.signatureMat B.2 (sumForm (A ++ [i] ++ Bl) W)) :
    (T.counitAt B p s).1 = B.1.take p ++ B.1.drop (p + 1) ∧
      Represents R.signatureMat (T.counitAt B p s).2 (sumForm (A ++ Bl) W) := by
  unfold counitAt
  rw [dite_of_pos hc]
  refine ⟨?_, ?_⟩
  · have e := T.growAt_fst B p (s, Degree.canon (chargeAt B.1 p)) _ (T.counit_in_of s hc) [] (T.counit_out s _)
    rw [ite_of_pos hp] at e
    exact e.trans (by simp)
  have := T.represents_effect B p _ _ (T.counit_in_of s hc) (T.counit_out s _) (fun _ => 1)
    (T.counit_coupon TL s _) A Bl i W hA hp hlen hB
  simpa using this

include TL in
/-- An edge step keeps the representation of the value. -/
theorem represents_edgeAt (B : T.Build) (p : ℕ) (s : Bool) (A Bl : List ℕ) (i : ℕ) {M : ℕ}
    (hAN : ∀ j ∈ A, j < M) (hBN : ∀ j ∈ Bl, j < M) (hi : i < M)
    (W : (Fin M → Fin q) → L.K) (hA : A.length = p) (hp : B.1[p]? = some (s, Degree.negOne))
    (hlen : B.1.length = p + 1 + Bl.length)
    (hB : Represents R.signatureMat B.2 (sumForm (A ++ [i] ++ Bl) W)) :
    Represents R.signatureMat (T.edgeAt B p s).2
      (sumForm (N := M + 1) (A ++ [M] ++ Bl) (fun c =>
        T.invRoot * embed (blockAt Pr s (extend c i) (c (Fin.last M))) *
          W (fun j => c j.castSucc))) :=
  T.represents_grow B p _ _ _ _ _ hp _ _ hB (T.gEdge s) (T.edge_coupon TL s) (fun cs hcs =>
    insertValue_edge p A Bl i hA hAN hBN hi (T.gEdge s)
      (fun x y => T.invRoot * embed (blockAt Pr s x y)) (fun y x => rfl) W cs
      (by simp at hcs; omega))

end ExpansionTable

end SymPlGH.Evaluation.Odd.Record
