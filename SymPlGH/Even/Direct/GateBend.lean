module

public import SymPlGH.Even.Direct.GateTensor

/-!
# The reader squares of bent passages

Lemma 14.37 (the left rail passes a letter as the passage of the dual rail through the dual letter bent along the cup
and the cap of the letter; the right rail passes the dual letter as the bent passage bent again
along the rail), Lemma 14.34 (the reader squares of Lemma 14.24 are applied at each travelling
argument, bent for the reverse orientation),
Lemma 14.23 (a genuine cup intertwines Theta_i with its mate, Lemma 13.23).

A passage `rot : [a', r] → [r', a']` of a strand through a letter `a'`, bent along a cup `[] → [a, a']` and a cap
`[a', a] → []` (`bentPass`), is a passage `[r, a] → [a, r']` of the strand through `a`. If `rot` carries the reader of
`a'` at the slot `i` from its input to its output and the cup and the cap are diagonal at `i` (the reader of `a` at `i`
and that of `a'` at `i` agree on the cup and on the cap), the bent passage carries the reader of `a` at `i` from its
input to its output (`RecordDatum.bentPass_square`): the reader follows the strand of `a` through the cap, the passage
and the cup. A passage `X : [r', b] → [b, r]` carrying the reader of `b`, bent along a cup `[] → [A', r']` and a cap
`[r, A] → []` of a strand (`strandBent`, `[b, A] → [A', b]`), carries the reader of `b` across the strand
(`RecordDatum.strandBent_square`); the reader does not meet the cup and the cap of the strand. The letters of the
strands on the two sides of a passage are independent: at a typed datum the rails change lift across the letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false
set_option linter.unusedSectionVars false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped BigOperators Kronecker

/-- Optional positions from the list of the positions of the letters. -/
def optPos (l : List (Option ℕ)) (k : ℕ) : Option ℕ := l.getD k none

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- Appending optional positions of two lists gives the optional positions of the concatenation. -/
theorem appendPosO_optPos (u : List (Fin R.letters)) (l l' : List (Option ℕ)) (h : l.length = u.length) :
    R.appendPosO u (optPos l) (optPos l') = optPos (l ++ l') := by
  funext k
  unfold appendPosO optPos
  by_cases hk : k < u.length
  · rw [ite_eq_left hk, List.getD_append _ _ _ _ (by omega)]
  · rw [ite_eq_right hk, List.getD_append_right _ _ _ _ (by omega), h]

/-- The readers at optional positions of a concatenation reading only the second word. -/
theorem selAtO_append_none_left (laws : R.Laws) (w u : List (Fin R.letters)) (p : ℕ → Option ℕ) :
    R.selAtO laws (w ++ u) (R.appendPosO w (fun _ => none) p) =
      (passOn (wordPassage (R.refPassage laws) w) (R.selAtO laws u p)).submatrix (catEquiv w u) (catEquiv w u) := by
  rw [R.selAtO_append laws, R.selAtO_none laws, RecordDatum.firstOn_one, Matrix.one_mul]

/-- The readers at optional positions of a concatenation reading only the first word. -/
theorem selAtO_append_none_right (laws : R.Laws) (v w : List (Fin R.letters)) (p : ℕ → Option ℕ) :
    R.selAtO laws (v ++ w) (R.appendPosO v p (fun _ => none)) =
      (firstOn (R.selAtO laws v p) (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv v w) := by
  rw [R.selAtO_append laws, R.selAtO_none laws, passOn_one, Matrix.mul_one]

/-- **An equality `U_g S = U_g S'` passes a tensor product with an identity first map.** -/
theorem eq_tensor_id_left (laws : R.Laws) (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ)
    (S S' : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') L.K)
    (h : R.unitOf laws g ℓ.2.2 * S = R.unitOf laws g ℓ.2.2 * S') :
    R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ *
        (passOn (wordPassage (R.refPassage laws) w) S).submatrix (catEquiv w u') (catEquiv w u') =
      R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ *
        (passOn (wordPassage (R.refPassage laws) w) S').submatrix (catEquiv w u') (catEquiv w u') := by
  rw [R.unitOf_tensor_id_left laws w g ℓ hc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← passOnR_eq_passOn, ← passOnR_eq_passOn, passOnR_mul, passOnR_mul, h]

/-- **An equality `S U_f = S' U_f` passes a tensor product with an identity second map.** -/
theorem eq_tensor_id_right (laws : R.Laws) {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ)
    (S S' : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K)
    (h : S * R.unitOf laws f ℓ.2.1 = S' * R.unitOf laws f ℓ.2.1) :
    (firstOn S (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv v w) *
        R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ =
      (firstOn S' (WordIdx R.letterDim w)).submatrix (catEquiv v w) (catEquiv v w) *
        R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ := by
  rw [R.unitOf_tensor_id_right laws f w ℓ hc, Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv,
    ← firstOnR_eq_firstOn, ← firstOnR_eq_firstOn, firstOnR_mul, firstOnR_mul, h]

/-- A consistent identity squares every reading. -/
theorem unitOf_id_square (laws : R.Laws) (w : List (Fin R.letters))
    (g : Expr.Labels R.Perms R.readerCount (Expr.id (S := R.signature) w))
    (hc : R.ConsistentNode laws (Expr.id w) g) (p : ℕ → Option ℕ) :
    R.unitOf laws (Expr.id w) g * R.selAtO laws w p = R.selAtO laws w p * R.unitOf laws (Expr.id w) g := by
  rw [R.unitOf_id laws w g hc, Matrix.one_mul, Matrix.mul_one]

/-- A map squares the readings reading no letter. -/
theorem unitOf_none_square (laws : R.Laws) {u v : List (Fin R.letters)} (e : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) :
    R.unitOf laws e ℓ * R.selAtO laws u (fun _ => none) = R.selAtO laws v (fun _ => none) * R.unitOf laws e ℓ := by
  rw [R.selAtO_none laws, R.selAtO_none laws, Matrix.one_mul, Matrix.mul_one]

end RecordDatum

/-! ## The bent passages -/

section Shapes

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A passage bent along a cup and a cap**: `[r, a] → [a, r']`, the cup of `a a'`, the passage `rot` of the strand
through `a'`, the cap of `a' a`. -/
def bentPass {a a' r r' : Fin R.letters} (cup : Expr R.signature [] [a, a'])
    (rot : Expr R.signature [a', r] [r', a']) (cap : Expr R.signature [a', a] []) :
    Expr R.signature ([] ++ [r, a]) ([a, r'] ++ []) :=
  Expr.comp (u := [] ++ [r, a]) (v := [a, a'] ++ [r, a]) (w := [a, r'] ++ [])
    (Expr.tensor (u := []) (v := [a, a']) (u' := [r, a]) (v' := [r, a]) cup (Expr.id [r, a]))
    (Expr.comp (u := [a] ++ ([a', r] ++ [a])) (v := [a] ++ ([r', a'] ++ [a])) (w := [a, r'] ++ [])
      (Expr.tensor (u := [a]) (v := [a]) (u' := [a', r] ++ [a]) (v' := [r', a'] ++ [a]) (Expr.id [a])
        (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])))
      (Expr.tensor (u := [a, r']) (v := [a, r']) (u' := [a', a]) (v' := []) (Expr.id [a, r']) cap))

/-- **A passage bent along the cup and the cap of a strand**: `[b, A] → [A', b]`, the cup of `A' r'`, the passage `X`
of `b` through the strand, from `r'` to `r`, the cap of `r A`. -/
def strandBent {b A A' r r' : Fin R.letters} (cup : Expr R.signature [] [A', r'])
    (X : Expr R.signature [r', b] [b, r]) (cap : Expr R.signature [r, A] []) :
    Expr R.signature ([] ++ [b, A]) ([A', b] ++ []) :=
  Expr.comp (u := [] ++ [b, A]) (v := [A', r'] ++ [b, A]) (w := [A', b] ++ [])
    (Expr.tensor (u := []) (v := [A', r']) (u' := [b, A]) (v' := [b, A]) cup (Expr.id [b, A]))
    (Expr.comp (u := [A'] ++ ([r', b] ++ [A])) (v := [A'] ++ ([b, r] ++ [A])) (w := [A', b] ++ [])
      (Expr.tensor (u := [A']) (v := [A']) (u' := [r', b] ++ [A]) (v' := [b, r] ++ [A]) (Expr.id [A'])
        (Expr.tensor (u := [r', b]) (v := [b, r]) (u' := [A]) (v' := [A]) X (Expr.id [A])))
      (Expr.tensor (u := [A', b]) (v := [A', b]) (u' := [r, A]) (v' := []) (Expr.id [A', b]) cap))

end Shapes

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}


/-- Appending optional positions after the empty word gives the second. -/
theorem appendPosO_nil (p p' : ℕ → Option ℕ) : R.appendPosO [] p p' = p' := by
  funext k
  simp [RecordDatum.appendPosO]

/-- **A passage bent along a cup and a cap carries the reader of the letter** (Lemmas 14.23, 14.34 and 14.37):
when the passage carries the reader of `a'` at `i` and the cup and the cap are diagonal at `i`, the bent passage
carries the reader of `a` at `i` from its input to its output. -/
theorem bentPass_square (laws : R.Laws) {a a' r r' : Fin R.letters} (cup : Expr R.signature [] [a, a'])
    (rot : Expr R.signature [a', r] [r', a']) (cap : Expr R.signature [a', a] [])
    (ℓ : Expr.Labels R.Perms R.readerCount (bentPass cup rot cap))
    (hc : R.ConsistentNode laws (bentPass cup rot cap) ℓ)
    (hF : SymPlGH.Record.Direct.Forced R laws (bentPass cup rot cap)) (i : ℕ)
    (hcup : ∀ ℓc, R.ConsistentNode laws cup ℓc → R.selAtO laws [a, a'] (optPos [some i, none]) * R.unitOf laws cup ℓc =
      R.selAtO laws [a, a'] (optPos [none, some i]) * R.unitOf laws cup ℓc)
    (hcap : ∀ ℓk, R.ConsistentNode laws cap ℓk → R.unitOf laws cap ℓk * R.selAtO laws [a', a] (optPos [some i, none]) =
      R.unitOf laws cap ℓk * R.selAtO laws [a', a] (optPos [none, some i]))
    (hrot : ∀ ℓr, R.ConsistentNode laws rot ℓr → R.unitOf laws rot ℓr * R.selAtO laws [a', r] (optPos [some i, none]) =
      R.selAtO laws [r', a'] (optPos [none, some i]) * R.unitOf laws rot ℓr) :
    R.unitOf laws (bentPass cup rot cap) ℓ * R.selAtO laws ([] ++ [r, a]) (optPos [none, some i]) =
      R.selAtO laws ([a, r'] ++ []) (optPos [some i, none]) * R.unitOf laws (bentPass cup rot cap) ℓ := by
  -- the three layers and their labels
  have hcA := hc.1
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  obtain ⟨⟨hFcup, -⟩, ⟨-, hFrot, -⟩, -, hFcap⟩ := hF
  have hU : R.unitOf laws (bentPass cup rot cap) ℓ =
      (R.unitOf laws (Expr.tensor (u := [a, r']) (v := [a, r']) (u' := [a', a]) (v' := []) (Expr.id [a, r']) cap)
          ℓ.2.2.2.2 : Matrix (R.Reg × WordIdx R.letterDim [a, r']) (R.Reg × WordIdx R.letterDim [a, r', a', a]) L.K) *
        (R.unitOf laws (Expr.tensor (u := [a]) (v := [a]) (u' := [a', r] ++ [a]) (v' := [r', a'] ++ [a])
          (Expr.id [a]) (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])))
          ℓ.2.2.2.1 : Matrix (R.Reg × WordIdx R.letterDim [a, r', a', a])
            (R.Reg × WordIdx R.letterDim [a, a', r, a]) L.K) *
        (R.unitOf laws (Expr.tensor (u := []) (v := [a, a']) (u' := [r, a]) (v' := [r, a]) cup (Expr.id [r, a]))
          ℓ.2.1 : Matrix (R.Reg × WordIdx R.letterDim [a, a', r, a]) (R.Reg × WordIdx R.letterDim [r, a]) L.K) := by
    unfold bentPass
    rw [R.unitOf_comp laws _ _ ℓ hc, R.unitOf_comp laws _ _ ℓ.2.2 hc.2.1]
  have tA := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) (Expr.id [r, a]) trivial _ hcA.2.1
  have tB := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws)
    (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])) ⟨hFrot, trivial⟩ _ hcB.2.1
  have tB' := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) (Expr.id [a]) trivial _ hcB.2.1.2.1
  have tC := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) cap hFcap _ hcC.2.1
  -- S1: the identity carries the reader of `a` past the cup
  have S1 := R.unitOf_tensor_square laws cup (Expr.id [r, a]) ℓ.2.1 hcA tA (p := fun _ => none) (q := fun _ => none)
    (p' := optPos [none, some i]) (q' := optPos [none, some i]) (R.unitOf_none_square laws cup _)
    (R.unitOf_id_square laws [r, a] _ hcA.2.1 _)
  have p1 : R.appendPosO [a, a'] (fun _ => none) (optPos [none, some i]) = optPos [none, none, none, some i] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [appendPosO_nil, p1] at S1
  -- S2: the passage and the identity carry the reader of `a` at the end
  have S2i := R.unitOf_tensor_square laws rot (Expr.id [a]) ℓ.2.2.2.1.2.2 hcB.2.1 tB' (p := fun _ => none)
    (q := fun _ => none) (p' := optPos [some i]) (q' := optPos [some i]) (R.unitOf_none_square laws rot _)
    (R.unitOf_id_square laws [a] _ hcB.2.1.2.1 _)
  have S2 := R.unitOf_tensor_square laws (Expr.id [a])
    (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])) ℓ.2.2.2.1 hcB tB
    (p := fun _ => none) (q := fun _ => none) (R.unitOf_none_square laws (Expr.id [a]) _) S2i
  have p2 : R.appendPosO [a] (fun _ => none) (R.appendPosO [a', r] (fun _ => none) (optPos [some i])) =
      optPos [none, none, none, some i] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p2' : R.appendPosO [a] (fun _ => none) (R.appendPosO [r', a'] (fun _ => none) (optPos [some i])) =
      optPos [none, none, none, some i] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [p2, p2'] at S2
  -- S3: the cap moves the reader from `a` to `a'`
  have S3 := R.eq_tensor_id_left laws [a, r'] cap ℓ.2.2.2.2 hcC _ _ (hcap _ hcC.2.1)
  rw [← R.selAtO_append_none_left laws, ← R.selAtO_append_none_left laws] at S3
  have p3 : R.appendPosO [a, r'] (fun _ => none) (optPos [some i, none]) = optPos [none, none, some i, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p3' : R.appendPosO [a, r'] (fun _ => none) (optPos [none, some i]) = optPos [none, none, none, some i] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [p3, p3'] at S3
  -- S4: the passage carries the reader of `a'`
  have S4i := R.unitOf_tensor_square laws rot (Expr.id [a]) ℓ.2.2.2.1.2.2 hcB.2.1 tB' (p := optPos [some i, none])
    (q := optPos [none, some i]) (p' := fun _ => none) (q' := fun _ => none) (hrot _ hcB.2.1.1)
    (R.unitOf_none_square laws (Expr.id [a]) _)
  have S4 := R.unitOf_tensor_square laws (Expr.id [a])
    (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])) ℓ.2.2.2.1 hcB tB
    (p := fun _ => none) (q := fun _ => none) (R.unitOf_none_square laws (Expr.id [a]) _) S4i
  have p4 : R.appendPosO [a] (fun _ => none) (R.appendPosO [a', r] (optPos [some i, none]) (fun _ => none)) =
      optPos [none, some i, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p4' : R.appendPosO [a] (fun _ => none) (R.appendPosO [r', a'] (optPos [none, some i]) (fun _ => none)) =
      optPos [none, none, some i, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [p4, p4'] at S4
  -- S5: the cup moves the reader from `a'` to `a`
  have S5 := R.eq_tensor_id_right laws cup [r, a] ℓ.2.1 hcA _ _ (hcup _ hcA.1).symm
  rw [← R.selAtO_append_none_right laws, ← R.selAtO_append_none_right laws] at S5
  have p5 : R.appendPosO [a, a'] (optPos [none, some i]) (fun _ => none) = optPos [none, some i, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p5' : R.appendPosO [a, a'] (optPos [some i, none]) (fun _ => none) = optPos [some i, none, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [p5, p5'] at S5
  -- S6: the identity of `a` carries the reader of `a` past the passage
  have S6i := R.unitOf_tensor_square laws rot (Expr.id [a]) ℓ.2.2.2.1.2.2 hcB.2.1 tB' (p := fun _ => none)
    (q := fun _ => none) (p' := fun _ => none) (q' := fun _ => none) (R.unitOf_none_square laws rot _)
    (R.unitOf_none_square laws (Expr.id [a]) _)
  have S6 := R.unitOf_tensor_square laws (Expr.id [a])
    (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])) ℓ.2.2.2.1 hcB tB
    (p := optPos [some i]) (q := optPos [some i]) (R.unitOf_id_square laws [a] _ hcB.1 _) S6i
  have p6 : R.appendPosO [a] (optPos [some i]) (R.appendPosO [a', r] (fun _ => none) (fun _ => none)) =
      optPos [some i, none, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p6' : R.appendPosO [a] (optPos [some i]) (R.appendPosO [r', a'] (fun _ => none) (fun _ => none)) =
      optPos [some i, none, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [p6, p6'] at S6
  -- S7: the cap leaves the reader of `a` at the output
  have S7 := R.unitOf_tensor_square laws (Expr.id [a, r']) cap ℓ.2.2.2.2 hcC tC (p := optPos [some i, none])
    (q := optPos [some i, none]) (p' := fun _ => none) (q' := fun _ => none)
    (R.unitOf_id_square laws [a, r'] _ hcC.1 _) (R.unitOf_none_square laws cap _)
  have p7 : R.appendPosO [a, r'] (optPos [some i, none]) (fun _ => none) = optPos [some i, none, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p7' : optPos [some i, none, none, none] = optPos [some i, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [optPos]
  rw [p7, p7'] at S7
  -- the chain in the flat words
  set UA : Matrix (R.Reg × WordIdx R.letterDim [a, a', r, a]) (R.Reg × WordIdx R.letterDim [r, a]) L.K :=
    R.unitOf laws (Expr.tensor (u := []) (v := [a, a']) (u' := [r, a]) (v' := [r, a]) cup (Expr.id [r, a])) ℓ.2.1
    with hUA
  set UB : Matrix (R.Reg × WordIdx R.letterDim [a, r', a', a]) (R.Reg × WordIdx R.letterDim [a, a', r, a]) L.K :=
    R.unitOf laws (Expr.tensor (u := [a]) (v := [a]) (u' := [a', r] ++ [a]) (v' := [r', a'] ++ [a])
      (Expr.id [a]) (Expr.tensor (u := [a', r]) (v := [r', a']) (u' := [a]) (v' := [a]) rot (Expr.id [a])))
      ℓ.2.2.2.1 with hUB
  set UC : Matrix (R.Reg × WordIdx R.letterDim [a, r']) (R.Reg × WordIdx R.letterDim [a, r', a', a]) L.K :=
    R.unitOf laws (Expr.tensor (u := [a, r']) (v := [a, r']) (u' := [a', a]) (v' := []) (Expr.id [a, r']) cap)
      ℓ.2.2.2.2 with hUC
  have T1 : UA * R.selAtO laws [r, a] (optPos [none, some i]) =
      R.selAtO laws [a, a', r, a] (optPos [none, none, none, some i]) * UA := S1
  have T2 : UB * R.selAtO laws [a, a', r, a] (optPos [none, none, none, some i]) =
      R.selAtO laws [a, r', a', a] (optPos [none, none, none, some i]) * UB := S2
  have T3 : UC * R.selAtO laws [a, r', a', a] (optPos [none, none, some i, none]) =
      UC * R.selAtO laws [a, r', a', a] (optPos [none, none, none, some i]) := S3
  have T4 : UB * R.selAtO laws [a, a', r, a] (optPos [none, some i, none, none]) =
      R.selAtO laws [a, r', a', a] (optPos [none, none, some i, none]) * UB := S4
  have T5 : R.selAtO laws [a, a', r, a] (optPos [none, some i, none, none]) * UA =
      R.selAtO laws [a, a', r, a] (optPos [some i, none, none, none]) * UA := S5
  have T6 : UB * R.selAtO laws [a, a', r, a] (optPos [some i, none, none, none]) =
      R.selAtO laws [a, r', a', a] (optPos [some i, none, none, none]) * UB := S6
  have T7 : UC * R.selAtO laws [a, r', a', a] (optPos [some i, none, none, none]) =
      R.selAtO laws [a, r'] (optPos [some i, none]) * UC := S7
  rw [hU]
  show UC * UB * UA * R.selAtO laws [r, a] (optPos [none, some i]) =
    R.selAtO laws [a, r'] (optPos [some i, none]) * (UC * UB * UA)
  calc UC * UB * UA * R.selAtO laws [r, a] (optPos [none, some i])
      = UC * (UB * (R.selAtO laws [a, a', r, a] (optPos [none, none, none, some i]) * UA)) := by
        rw [Matrix.mul_assoc, T1, Matrix.mul_assoc]
    _ = UC * R.selAtO laws [a, r', a', a] (optPos [none, none, none, some i]) * (UB * UA) := by
        rw [← Matrix.mul_assoc UB, T2]; simp only [Matrix.mul_assoc]
    _ = UC * R.selAtO laws [a, r', a', a] (optPos [none, none, some i, none]) * (UB * UA) := by
        rw [T3]
    _ = UC * (UB * (R.selAtO laws [a, a', r, a] (optPos [none, some i, none, none]) * UA)) := by
        rw [Matrix.mul_assoc, ← Matrix.mul_assoc _ UB UA, ← T4]; simp only [Matrix.mul_assoc]
    _ = UC * (UB * (R.selAtO laws [a, a', r, a] (optPos [some i, none, none, none]) * UA)) := by
        rw [T5]
    _ = UC * R.selAtO laws [a, r', a', a] (optPos [some i, none, none, none]) * (UB * UA) := by
        rw [← Matrix.mul_assoc UB, T6]; simp only [Matrix.mul_assoc]
    _ = R.selAtO laws [a, r'] (optPos [some i, none]) * (UC * UB * UA) := by
        rw [T7]; simp only [Matrix.mul_assoc]

/-- **A passage of a letter bent along the cup and the cap of a strand carries the reader of the letter across the
strand** (Lemma 14.37: the right rail passes the dual letter). -/
theorem strandBent_square (laws : R.Laws) {b A A' r r' : Fin R.letters} (cup : Expr R.signature [] [A', r'])
    (X : Expr R.signature [r', b] [b, r]) (cap : Expr R.signature [r, A] [])
    (ℓ : Expr.Labels R.Perms R.readerCount (strandBent cup X cap))
    (hc : R.ConsistentNode laws (strandBent cup X cap) ℓ)
    (hF : SymPlGH.Record.Direct.Forced R laws (strandBent cup X cap)) (j : ℕ)
    (hX : ∀ ℓx, R.ConsistentNode laws X ℓx → R.unitOf laws X ℓx * R.selAtO laws [r', b] (optPos [none, some j]) =
      R.selAtO laws [b, r] (optPos [some j, none]) * R.unitOf laws X ℓx) :
    R.unitOf laws (strandBent cup X cap) ℓ * R.selAtO laws ([] ++ [b, A]) (optPos [some j, none]) =
      R.selAtO laws ([A', b] ++ []) (optPos [none, some j]) * R.unitOf laws (strandBent cup X cap) ℓ := by
  have hcA := hc.1
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  obtain ⟨⟨-, -⟩, ⟨-, hFX, -⟩, -, hFcap⟩ := hF
  have hU : R.unitOf laws (strandBent cup X cap) ℓ =
      (R.unitOf laws (Expr.tensor (u := [A', b]) (v := [A', b]) (u' := [r, A]) (v' := []) (Expr.id [A', b]) cap)
          ℓ.2.2.2.2 : Matrix (R.Reg × WordIdx R.letterDim [A', b]) (R.Reg × WordIdx R.letterDim [A', b, r, A]) L.K) *
        (R.unitOf laws (Expr.tensor (u := [A']) (v := [A']) (u' := [r', b] ++ [A]) (v' := [b, r] ++ [A])
          (Expr.id [A']) (Expr.tensor (u := [r', b]) (v := [b, r]) (u' := [A]) (v' := [A]) X (Expr.id [A])))
          ℓ.2.2.2.1 : Matrix (R.Reg × WordIdx R.letterDim [A', b, r, A])
            (R.Reg × WordIdx R.letterDim [A', r', b, A]) L.K) *
        (R.unitOf laws (Expr.tensor (u := []) (v := [A', r']) (u' := [b, A]) (v' := [b, A]) cup (Expr.id [b, A]))
          ℓ.2.1 : Matrix (R.Reg × WordIdx R.letterDim [A', r', b, A]) (R.Reg × WordIdx R.letterDim [b, A]) L.K) := by
    unfold strandBent
    rw [R.unitOf_comp laws _ _ ℓ hc, R.unitOf_comp laws _ _ ℓ.2.2 hc.2.1]
  have tA := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) (Expr.id [b, A]) trivial _ hcA.2.1
  have tB := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws)
    (Expr.tensor (u := [r', b]) (v := [b, r]) (u' := [A]) (v' := [A]) X (Expr.id [A])) ⟨hFX, trivial⟩ _ hcB.2.1
  have tB' := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) (Expr.id [A]) trivial _ hcB.2.1.2.1
  have tC := SymPlGH.Record.Direct.forced_topLabel (R := R) (laws := laws) cap hFcap _ hcC.2.1
  have S1 := R.unitOf_tensor_square laws cup (Expr.id [b, A]) ℓ.2.1 hcA tA (p := fun _ => none) (q := fun _ => none)
    (p' := optPos [some j, none]) (q' := optPos [some j, none]) (R.unitOf_none_square laws cup _)
    (R.unitOf_id_square laws [b, A] _ hcA.2.1 _)
  have p1 : R.appendPosO [A', r'] (fun _ => none) (optPos [some j, none]) = optPos [none, none, some j, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [appendPosO_nil, p1] at S1
  have S2i := R.unitOf_tensor_square laws X (Expr.id [A]) ℓ.2.2.2.1.2.2 hcB.2.1 tB' (p := optPos [none, some j])
    (q := optPos [some j, none]) (p' := fun _ => none) (q' := fun _ => none) (hX _ hcB.2.1.1)
    (R.unitOf_none_square laws (Expr.id [A]) _)
  have S2 := R.unitOf_tensor_square laws (Expr.id [A'])
    (Expr.tensor (u := [r', b]) (v := [b, r]) (u' := [A]) (v' := [A]) X (Expr.id [A])) ℓ.2.2.2.1 hcB tB
    (p := fun _ => none) (q := fun _ => none) (R.unitOf_none_square laws (Expr.id [A']) _) S2i
  have p2 : R.appendPosO [A'] (fun _ => none) (R.appendPosO [r', b] (optPos [none, some j]) (fun _ => none)) =
      optPos [none, none, some j, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p2' : R.appendPosO [A'] (fun _ => none) (R.appendPosO [b, r] (optPos [some j, none]) (fun _ => none)) =
      optPos [none, some j, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [p2, p2'] at S2
  have S3 := R.unitOf_tensor_square laws (Expr.id [A', b]) cap ℓ.2.2.2.2 hcC tC (p := optPos [none, some j])
    (q := optPos [none, some j]) (p' := fun _ => none) (q' := fun _ => none)
    (R.unitOf_id_square laws [A', b] _ hcC.1 _) (R.unitOf_none_square laws cap _)
  have p3 : R.appendPosO [A', b] (optPos [none, some j]) (fun _ => none) = optPos [none, some j, none, none] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have p3' : optPos [none, some j, none, none] = optPos [none, some j] := by
    funext k; rcases k with _ | _ | _ | _ | k <;> simp [optPos]
  rw [p3] at S3
  set UA : Matrix (R.Reg × WordIdx R.letterDim [A', r', b, A]) (R.Reg × WordIdx R.letterDim [b, A]) L.K :=
    R.unitOf laws (Expr.tensor (u := []) (v := [A', r']) (u' := [b, A]) (v' := [b, A]) cup (Expr.id [b, A])) ℓ.2.1
    with hUA
  set UB : Matrix (R.Reg × WordIdx R.letterDim [A', b, r, A]) (R.Reg × WordIdx R.letterDim [A', r', b, A]) L.K :=
    R.unitOf laws (Expr.tensor (u := [A']) (v := [A']) (u' := [r', b] ++ [A]) (v' := [b, r] ++ [A])
      (Expr.id [A']) (Expr.tensor (u := [r', b]) (v := [b, r]) (u' := [A]) (v' := [A]) X (Expr.id [A])))
      ℓ.2.2.2.1 with hUB
  set UC : Matrix (R.Reg × WordIdx R.letterDim [A', b]) (R.Reg × WordIdx R.letterDim [A', b, r, A]) L.K :=
    R.unitOf laws (Expr.tensor (u := [A', b]) (v := [A', b]) (u' := [r, A]) (v' := []) (Expr.id [A', b]) cap)
      ℓ.2.2.2.2 with hUC
  have T1 : UA * R.selAtO laws [b, A] (optPos [some j, none]) =
      R.selAtO laws [A', r', b, A] (optPos [none, none, some j, none]) * UA := S1
  have T2 : UB * R.selAtO laws [A', r', b, A] (optPos [none, none, some j, none]) =
      R.selAtO laws [A', b, r, A] (optPos [none, some j, none, none]) * UB := S2
  have T3 : UC * R.selAtO laws [A', b, r, A] (optPos [none, some j, none, none]) =
      R.selAtO laws [A', b] (optPos [none, some j]) * UC := by
    rw [← p3']
    exact S3
  rw [hU]
  show UC * UB * UA * R.selAtO laws [b, A] (optPos [some j, none]) =
    R.selAtO laws [A', b] (optPos [none, some j]) * (UC * UB * UA)
  rw [Matrix.mul_assoc, T1, ← Matrix.mul_assoc, Matrix.mul_assoc UC, T2, ← Matrix.mul_assoc, T3]
  simp only [Matrix.mul_assoc]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record
