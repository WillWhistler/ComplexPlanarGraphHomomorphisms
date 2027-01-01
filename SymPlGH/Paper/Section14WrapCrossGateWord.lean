module

public import SymPlGH.Paper.Section14WrapCrossBandRegroup
public import SymPlGH.Paper.Section14WrapCrossFactor
public import SymPlGH.Paper.Section14WrapCrossChi
public import SymPlGH.Paper.Section14PlusWrapBandSlotsOf

/-!
# The gate of a crossing wrap by a string factors at matched slots (Lemma 14.51)

In the proof of Lemma 14.51 the map `Ω` of a wrap is injective: the cup of a numbered letter between a summand and its
image under the matching is a nonzero multiple of an isometry, and the crossings of the letters with the colour wires
are unitary and respect the numbered parts number by number. At a crossing wrap by a string `Y` of several letters the
gate (`wrapYGate`) is the identity of the port beside the cups of `Y`, then the crossings of the colour wires with `Y`
beside the identities of `Y^∨`. When the identity of the port and the identities of `Y^∨` have the value `1`, the
readers of the output of the cups at given slots factor through them, and the crossings carry the readers of `Y` at
the slots of their input to those of their output and factor, the readers of the output of the gate at those slots
factor through its value (`wrapYGate_fac`).

* `square_tensor_one_right_reads`, `crossFac_tensor_one_right_reads`: a second map of value `1` carrying readers;
* `wrapYGate_fac`: **the gate of a crossing wrap by a string factors at matched slots**;
* `bandCastOut_fac`: the same with the output word read along an equality.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct SymPlGH.Paper.Section14Record
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section TensorOne

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A square passes a tensor product with a second map of value `1` whose word carries readers.** -/
theorem square_tensor_one_right_reads {u v w : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature w w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (hg : R.unitOf laws g ℓ.2.2 = 1) (p q r : ℕ → Option ℕ)
    (h : R.selAtO laws v q * R.unitOf laws f ℓ.2.1 * R.selAtO laws u p =
      R.selAtO laws v q * R.unitOf laws f ℓ.2.1) :
    R.selAtO laws (v ++ w) (R.appendPosO v q r) * R.unitOf laws (Expr.tensor f g) ℓ *
        R.selAtO laws (u ++ w) (R.appendPosO u p r) =
      R.selAtO laws (v ++ w) (R.appendPosO v q r) * R.unitOf laws (Expr.tensor f g) ℓ := by
  rw [R.selAtO_append_cat laws, R.selAtO_append_cat laws, R.unitOf_tensor_one_right laws f g ℓ hc hg,
    Matrix.submatrix_mul_equiv, Matrix.submatrix_mul_equiv]
  congr 1
  set Fq := firstOn (R.selAtO laws v q) (WordIdx R.letterDim w) with hFq
  set Fp := firstOn (R.selAtO laws u p) (WordIdx R.letterDim w) with hFp
  set Pv := passOn (wordPassage (R.refPassage laws) v) (R.selAtO laws w r) with hPv
  set Pu := passOn (wordPassage (R.refPassage laws) u) (R.selAtO laws w r) with hPu
  set Uf := firstOnR (R.unitOf laws f ℓ.2.1) (WordIdx R.letterDim w) with hUf
  have c1 : Uf * Pu = Pv * Uf :=
    R.firstOnR_passOn_comm (wordPassage (R.refPassage laws) u) (wordPassage (R.refPassage laws) v)
      (R.term_rightLin laws f ℓ.2.1) (fun x => R.selAtO_leftLinear laws w r x)
  have c2 : Fp * Pu = Pu * Fp :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) u) (R.selAtO_rightLin laws u p)
      (fun x => R.selAtO_leftLinear laws w r x)
  have c3 : Pu * Pu = Pu := by rw [hPu, passOn_mul, selAtO_idem laws]
  have c4 : Fq * Uf * Fp = Fq * Uf := by
    rw [hFq, hFp, hUf, ← firstOnR_eq_firstOn, ← firstOnR_eq_firstOn, firstOnR_mul, firstOnR_mul, h]
  calc Fq * Pv * Uf * (Fp * Pu) = Fq * (Pv * Uf) * Fp * Pu := by simp only [Matrix.mul_assoc]
    _ = Fq * Uf * (Pu * Fp) * Pu := by rw [← c1]; simp only [Matrix.mul_assoc]
    _ = Fq * Uf * Fp * (Pu * Pu) := by rw [← c2]; simp only [Matrix.mul_assoc]
    _ = Fq * (Uf * Pu) := by rw [c3, c4, Matrix.mul_assoc]
    _ = Fq * Pv * Uf := by rw [c1]; simp only [Matrix.mul_assoc]

/-- **Factoring passes a tensor product with a second map of value `1` whose word carries readers.** -/
theorem crossFac_tensor_one_right_reads {u v w : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature w w) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (hg : R.unitOf laws g ℓ.2.2 = 1) (q r : ℕ → Option ℕ)
    (h : CrossFac (R.selAtO laws v q) (R.unitOf laws f ℓ.2.1)) :
    CrossFac (R.selAtO laws (v ++ w) (R.appendPosO v q r)) (R.unitOf laws (Expr.tensor f g) ℓ) := by
  rw [R.selAtO_append_cat laws, R.unitOf_tensor_one_right laws f g ℓ hc hg]
  set F := firstOn (R.selAtO laws v q) (WordIdx R.letterDim w) with hF
  set Pv := passOn (wordPassage (R.refPassage laws) v) (R.selAtO laws w r) with hPv
  have hcomm : F * Pv = Pv * F :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) v) (R.selAtO_rightLin laws v q)
      (fun x => R.selAtO_leftLinear laws w r x)
  obtain ⟨Z, hZ⟩ := h
  refine ⟨(firstOnR Z (WordIdx R.letterDim w)).submatrix (catEquiv u w) (catEquiv v w), ?_⟩
  rw [Matrix.submatrix_mul_equiv (firstOnR _ _) (firstOnR Z _), Matrix.submatrix_mul_equiv]
  congr 1
  rw [firstOnR_mul, hcomm, Matrix.mul_assoc, hF, ← firstOnR_eq_firstOn, firstOnR_mul, hZ]

end TensorOne

section Gate

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

set_option maxHeartbeats 1600000 in
/-- **The gate of a crossing wrap by a string factors at matched slots** (Lemma 14.51): let the identity `eP` of the
port and the identities `IR` of the dual string have the value `1`, let the readers of the output of the cups `cupE`
of the string at the slots `pIn` of the string and `pR` of its dual factor through them, and let the crossings `χ` see
only the readers of their input, the string being read there at `pIn`, and factor, for the readers of their output
reading the string at `pL` and the port word at `o'`. Then the readers of the output of the gate (the string at `pL`,
the port word at `o'`, the dual string at `pR`) factor through its value. -/
theorem wrapYGate_fac {w up Lw Rd Cw : List (Fin R.letters)} (eP : OExpr R.signature w w)
    (cupE : OExpr R.signature [] Cw) (IR : OExpr R.signature Rd Rd) (chiE : OExpr R.signature (w ++ Lw) (Lw ++ up))
    (h₁ : (w ++ Lw) ++ Rd = w ++ Cw)
    (heP : ∀ ℓP, R.ConsistentNode laws eP ℓP → R.unitOf laws eP ℓP = 1)
    (hIR : ∀ ℓI, R.ConsistentNode laws IR ℓI → R.unitOf laws IR ℓI = 1) (pL pIn pR o' : ℕ → Option ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (wrapYGate eP cupE IR chiE h₁))
    (hcup : CrossFac (R.selAtO laws Cw (R.appendPosO Lw pIn pR)) (R.unitOf laws cupE ℓ.2.1.2.2))
    (hχ : ∀ ℓe : Expr.Labels R.Perms R.readerCount (Expr.tensor chiE IR), HEq ℓe ℓ.2.2 →
      R.ConsistentNode laws chiE ℓe.2.1 → ∃ oP : ℕ → Option ℕ,
      R.selAtO laws (Lw ++ up) (R.appendPosO Lw pL o') * R.unitOf laws chiE ℓe.2.1 *
          R.selAtO laws (w ++ Lw) (R.appendPosO w oP pIn) =
        R.selAtO laws (Lw ++ up) (R.appendPosO Lw pL o') * R.unitOf laws chiE ℓe.2.1 ∧
      CrossFac (R.selAtO laws (Lw ++ up) (R.appendPosO Lw pL o')) (R.unitOf laws chiE ℓe.2.1))
    (hc : R.ConsistentNode laws (wrapYGate eP cupE IR chiE h₁) ℓ) :
    CrossFac (R.selAtO laws ((Lw ++ up) ++ Rd) (R.appendPosO (Lw ++ up) (R.appendPosO Lw pL o') pR))
      (R.unitOf laws (wrapYGate eP cupE IR chiE h₁) ℓ) := by
  classical
  have hCw : Cw = Lw ++ Rd := List.append_cancel_left (h₁.symm.trans (List.append_assoc w Lw Rd))
  subst hCw
  have e := R.unitOf_comp laws (Expr.tensor eP cupE) (castSource h₁ (Expr.tensor chiE IR)) ℓ hc
  erw [e]
  obtain ⟨p, ⟨oP, rfl⟩, hsq, hL⟩ := castSource_exists_fac laws h₁ (Expr.tensor chiE IR)
    (R.selAtO laws ((Lw ++ up) ++ Rd) (R.appendPosO (Lw ++ up) (R.appendPosO Lw pL o') pR))
    (fun p => ∃ oP : ℕ → Option ℕ, p = R.appendPosO (w ++ Lw) (R.appendPosO w oP pIn) pR) ℓ.2.2 hc.2.1
    (fun ℓe he hce => by
      obtain ⟨oP, hsqχ, hfχ⟩ := hχ ℓe he hce.1
      have hg := hIR _ hce.2.1
      exact ⟨_, ⟨oP, rfl⟩, square_tensor_one_right_reads laws chiE IR ℓe hce hg _ _ _ hsqχ,
        crossFac_tensor_one_right_reads laws chiE IR ℓe hce hg _ _ hfχ⟩)
  refine crossFac_comp hsq hL ?_
  have hpos : R.selAtO laws (w ++ (Lw ++ Rd)) (R.appendPosO (w ++ Lw) (R.appendPosO w oP pIn) pR) =
      R.selAtO laws (w ++ (Lw ++ Rd)) (R.appendPosO w oP (R.appendPosO Lw pIn pR)) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    simp only [List.length_append] at hk
    simp only [RecordDatum.appendPosO, List.length_append]
    by_cases h1 : k < w.length
    · simp [h1, show k < w.length + Lw.length by omega]
    · by_cases h2 : k < w.length + Lw.length
      · simp [h1, h2, show k - w.length < Lw.length by omega]
      · simp [h1, h2, show ¬ k - w.length < Lw.length by omega, Nat.sub_sub]
  rw [hpos, R.unitOf_tensor_one_left laws eP _ ℓ.2.1 hc.1 (heP _ hc.1.1)]
  exact crossFac_passOnR_reads laws w oP (R.appendPosO Lw pIn pR) _ hcup

end Gate

section Cups

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws) {ι : Type} {fa fb : ι → Fin R.letters}
  (rc : ∀ x, Expr R.signature [] [fa x, fb x])

/-- **The slots of the output of the nested cups of a string of `m` letters**: the left letter numbered `k` (from the
outside in) at `ns k`, and its dual at the same number. -/
def bandCupPos (m : ℕ) (ns : ℕ → ℕ) (k : ℕ) : Option ℕ := if k < m then some (ns k) else some (ns (2 * m - 1 - k))

/-- **The read cup of every letter of a string factors at its slots**: at labels `ν` of the nested cups, the readers of
the output of the read cup of the letter numbered `k` at `ns k` factor through it. -/
def BandCupsFac : (Xs : List ι) → (ℕ → ℕ) → Expr.Labels R.Perms R.readerCount (bandCupE rc Xs) → Prop
  | [], _, _ => True
  | [x], ns, ν => CrossFac (R.selAtO laws [fa x, fb x] (optPos [some (ns 0), some (ns 0)])) (R.unitOf laws (rc x) ν)
  | x :: x' :: X, ns, ν => CrossFac (R.selAtO laws [fa x, fb x] (optPos [some (ns 0), some (ns 0)]))
      (R.unitOf laws (rc x) ν.2.1) ∧ BandCupsFac (x' :: X) (fun k => ns (k + 1)) ν.2.2.2.2.2.1

theorem length_bandCupW : ∀ Xs : List ι, (bandCupW fa fb Xs).length = 2 * Xs.length
  | [] => rfl
  | x :: X => by simp [bandCupW, length_bandCupW X]; omega

set_option maxHeartbeats 1600000 in
/-- **The nested read cups of a string factor at matched slots** (Lemma 14.51): at consistent labels whose top labels
of the nested cups of the rests are `1`, when the read cup of every letter factors at its slots, the readers of the
output of the nested cups at those slots factor through them. -/
theorem bandCupE_fac : ∀ (Xs : List ι) (ns : ℕ → ℕ) (ν : Expr.Labels R.Perms R.readerCount (bandCupE rc Xs)),
    R.ConsistentNode laws (bandCupE rc Xs) ν → BandCupsTop rc Xs ν → BandCupsFac laws rc Xs ns ν →
    CrossFac (R.selAtO laws (bandCupW fa fb Xs) (bandCupPos Xs.length ns)) (R.unitOf laws (bandCupE rc Xs) ν)
  | [], _, ν, hc, _, _ => by
      change CrossFac (R.selAtO laws ([] : List (Fin R.letters)) _)
        (R.unitOf laws (Expr.id ([] : List (Fin R.letters))) ν)
      refine ⟨1, ?_⟩
      rw [R.unitOf_id laws [] ν hc, Matrix.one_mul, Matrix.mul_one]
  | [x], ns, ν, _, _, hF => by
      have e : R.selAtO laws (bandCupW fa fb [x]) (bandCupPos 1 ns) =
          R.selAtO laws [fa x, fb x] (optPos [some (ns 0), some (ns 0)]) := by
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        simp only [bandCupW, List.nil_append, List.cons_append, List.length_cons,
          List.length_nil] at hk
        rcases k with _ | _ | k
        · simp [bandCupPos, optPos]
        · simp [bandCupPos, optPos]
        · omega
      show CrossFac (R.selAtO laws (bandCupW fa fb [x]) (bandCupPos 1 ns)) _
      rw [e]
      exact hF
  | x :: x' :: X, ns, ν, hc, hT, hF => by
      classical
      obtain ⟨htopB, hT'⟩ := hT
      obtain ⟨hFx, hF'⟩ := hF
      set W := bandCupW fa fb (x' :: X) with hW
      have hWl : W.length = 2 * (X.length + 1) := by rw [hW, length_bandCupW]; simp
      have IH := bandCupE_fac (x' :: X) (fun k => ns (k + 1)) ν.2.2.2.2.2.1 hc.2.1.2.1.1 hT' hF'
      have hposO : R.selAtO laws (bandCupW fa fb (x :: x' :: X)) (bandCupPos (x :: x' :: X).length ns) =
          R.selAtO laws ([fa x] ++ (W ++ [fb x])) (R.appendPosO [fa x] (optPos [some (ns 0)])
            (R.appendPosO W (bandCupPos (x' :: X).length (fun k => ns (k + 1))) (optPos [some (ns 0)]))) := by
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        rw [length_bandCupW] at hk
        simp only [List.length_cons] at hk
        unfold RecordDatum.appendPosO bandCupPos
        simp only [List.length_cons, List.length_nil, hWl]
        rcases k with _ | k
        · simp [optPos]
        · by_cases h1 : k < 2 * (X.length + 1)
          · by_cases h2 : k < X.length + 1
            · simp [h1, h2, show k + 1 < X.length + 1 + 1 by omega]
            · simp only [h1, h2, show ¬ (k + 1 < X.length + 1 + 1) by omega, show ¬ (k + 1 < 0 + 1) by omega,
                show k + 1 - (0 + 1) = k by omega, ite_true, ite_false, Option.some.injEq]
              exact congrArg ns (by omega)
          · have hk2 : k = 2 * (X.length + 1) := by omega
            subst hk2
            simp only [show ¬ (2 * (X.length + 1) + 1 < X.length + 1 + 1) by omega,
              show ¬ (2 * (X.length + 1) + 1 - (0 + 1) < 2 * (X.length + 1)) by omega,
              show ¬ (2 * (X.length + 1) + 1 < 0 + 1) by omega,
              show 2 * (X.length + 1) + 1 - (0 + 1) - 2 * (X.length + 1) = 0 by omega, ite_false, optPos,
              List.getD_cons_zero]
            exact congrArg (fun t => some (ns t)) (by omega)
      have hposI : R.selAtO laws ([fa x] ++ [fb x]) (R.appendPosO [fa x] (optPos [some (ns 0)])
            (R.appendPosO [] (fun _ => none) (optPos [some (ns 0)]))) =
          R.selAtO laws [fa x, fb x] (optPos [some (ns 0), some (ns 0)]) := by
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        simp only [List.nil_append, List.cons_append, List.length_cons, List.length_nil] at hk
        rcases k with _ | _ | k
        · simp [RecordDatum.appendPosO, optPos]
        · simp [RecordDatum.appendPosO, optPos]
        · omega
      have hcI := hc.2.1
      have hcB := hcI.2.1
      have htop : R.topLabel (Expr.tensor (bandCupE rc (x' :: X)) (Expr.id [fb x])) ν.2.2.2.2 = 1 := by
        show ν.2.2.2.2.1 = 1
        rw [hcB.2.2, R.topLabel_eq_top, htopB, one_mul]
        exact hcB.2.1
      have h0 : LayerOK (R.selAtO laws W (bandCupPos (x' :: X).length (fun k => ns (k + 1))))
          (R.unitOf laws (bandCupE rc (x' :: X)) ν.2.2.2.2.2.1) (R.selAtO laws [] (fun _ => none)) :=
        ⟨by simp [RecordDatum.selAtO], IH.dich⟩
      have hLB := layerOK_tensor_id_right_reads laws (bandCupE rc (x' :: X)) [fb x] ν.2.2.2.2 hcB
        (fun _ => none) _ (optPos [some (ns 0)]) h0
      have hLV := layerOK_tensor_id_left_reads laws [fa x] _ ν.2.2 hcI htop (optPos [some (ns 0)]) _ _ hLB
      rw [hposI] at hLV
      have hFV := crossFac_tensor_id_left_reads laws [fa x] _ ν.2.2 hcI (optPos [some (ns 0)]) _
        (crossFac_tensor_id_right_reads laws (bandCupE rc (x' :: X)) [fb x] ν.2.2.2.2 hcB _ (optPos [some (ns 0)]) IH)
      show CrossFac _ (R.unitOf laws (Expr.comp (rc x) (Expr.tensor (Expr.id [fa x])
        (Expr.tensor (bandCupE rc (x' :: X)) (Expr.id [fb x])))) ν)
      have hU := R.unitOf_comp laws (rc x) (Expr.tensor (Expr.id [fa x])
        (Expr.tensor (bandCupE rc (x' :: X)) (Expr.id [fb x]))) ν hc
      rw [hposO]
      erw [hU]
      exact crossFac_comp hLV.1 hFV hFx

end Cups

end SymPlGH.Paper.StepsDiscs
