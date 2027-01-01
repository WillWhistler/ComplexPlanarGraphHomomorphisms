module

public import SymPlGH.Paper.Section14WrapTensorReads
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesGate

/-!
# The dichotomy of the gate of a crossing wrap (Lemma 14.51)

The gate `gateXE eP rc χ` of a crossing wrap by one letter is the identity `eP` of the port (a value `1`) beside the
read cup `rc` of the letter, then the crossings `χ` beside the identity of the dual letter. The readers of its output
(the letter at `i`, the port word at `o'`, the dual letter at `j`) factor through its value or kill it (`Dich`) when
the crossings see only the readers of their input and factor or are killed, the letter being read at their input at a
slot `n` (`gateXE_dich`): the first layer is the read cup beside the readers of the port, which factors when the slots
`n`, `j` and those of the cup agree and vanishes otherwise.

* `unitOf_tensor_one_left`: a tensor product with a first map of value `1`;
* `dich_readCupT`: the readers of the output of a read cup at two slots factor or kill it;
* `castSource_exists_layerOK`: a cast of the source keeps a layer;
* `gateXE_dich`: **the dichotomy of the gate**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **A tensor product with a first map of value `1`** has the value `1 ⊗ U_g` through the passage of its word. -/
theorem unitOf_tensor_one_left (laws : R.Laws) {w u' v' : List (Fin R.letters)} (f : Expr R.signature w w)
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (hf : R.unitOf laws f ℓ.2.1 = 1) :
    R.unitOf laws (Expr.tensor f g) ℓ =
      (passOnR (wordPassage (R.refPassage laws) w) (R.unitOf laws g ℓ.2.2)).submatrix (catEquiv w v')
        (catEquiv w u') := by
  rw [R.unitOf_tensor laws f g ℓ hc, tensorConj_eq]
  have hid : atUnit (R.regAlgebra laws) (R.termOf laws f ℓ.2.1) = 1 := hf
  rw [hid, Matrix.one_mul, onFirst_cinv_eq_passFirstInv]
  rfl

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section Gate

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The readers of the output of a read cup at two slots factor through it or kill it** (Lemmas 14.23 and 14.51):
it factors when the two slots agree with those of the cup and with each other, and vanishes otherwise. -/
theorem dich_readCupT {a a' : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [a, a'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ) (i n : ℕ) :
    Dich (R.selAtO laws [a, a'] (optPos [some i, some n]))
      (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ) := by
  classical
  set Sp := R.selAtO laws [a, a'] (optPos [some i, some n]) with hSp
  have hUc := unitOf_readCupT laws cupT ℓ hc
  set rp := readsPos [a, a'] ℓ.2.2 with hrp
  rw [hUc, R.selAt_eq_selAtO laws]
  by_cases h0 : i = rp 0
  · by_cases h1 : n = rp 1
    · have hSpe : Sp = R.selAtO laws [a, a'] (fun k => some (rp k)) := by
        rw [hSp]
        refine R.selAtO_congr laws _ _ _ fun k hk => ?_
        rcases k with _ | _ | k
        · simp [optPos, h0]
        · simp [optPos, h1]
        · simp at hk
      by_cases hm : rp 0 = rp 1
      · obtain ⟨Z, hZ⟩ := hFc (rp 0) ℓ.2.1 hc.1
        have hSpm : R.selAtO laws [a, a'] (optPos [some i, some n]) =
            R.selAtO laws [a, a'] (optPos [some (rp 0), some (rp 0)]) := by
          refine R.selAtO_congr laws _ _ _ fun k hk => ?_
          rcases k with _ | _ | k
          · simp [optPos, h0]
          · simp [optPos, h1, hm]
          · simp at hk
        refine Or.inl ⟨Z, ?_⟩
        rw [← hSpe, Matrix.mul_assoc, ← Matrix.mul_assoc Sp Sp,
          R.selAtO_absorb laws _ _ _ (fun k _ => Or.inr rfl), hSp, hSpm]
        exact hZ
      · refine Or.inr ?_
        have hk := hKc (rp 0) (rp 1) hm ℓ.2.1 hc.1
        have he : R.selAtO laws [a, a'] (fun k => some (rp k)) =
            R.selAtO laws [a, a'] (optPos [some (rp 0), some (rp 1)]) := by
          refine R.selAtO_congr laws _ _ _ fun k hk => ?_
          rcases k with _ | _ | k
          · simp [optPos]
          · simp [optPos]
          · simp at hk
        rw [← Matrix.mul_assoc, he, Matrix.mul_assoc, hk, Matrix.mul_zero]
    · refine Or.inr ?_
      rw [← Matrix.mul_assoc, R.selAtO_mul_selAtO_eq_zero laws _ _ _ 1 (by simp) n (rp 1) (by simp [optPos])
        rfl h1, Matrix.zero_mul]
  · refine Or.inr ?_
    rw [← Matrix.mul_assoc, R.selAtO_mul_selAtO_eq_zero laws _ _ _ 0 (by simp) i (rp 0) (by simp [optPos])
      rfl h0, Matrix.zero_mul]

/-- **A cast of the source keeps a layer** seeing only the readers of its input at positions satisfying a predicate
(the positions being read off the letters by their places). -/
theorem castSource_exists_layerOK {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (Eo : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K)
    (Pp : (ℕ → Option ℕ) → Prop) (ℓ : Expr.Labels R.Perms R.readerCount (castSource h e))
    (hc : R.ConsistentNode laws (castSource h e) ℓ)
    (H : ∀ ℓe, R.ConsistentNode laws e ℓe → ∃ p, Pp p ∧ LayerOK Eo (R.unitOf laws e ℓe) (R.selAtO laws u p)) :
    ∃ p, Pp p ∧ LayerOK Eo (R.unitOf laws (castSource h e) ℓ) (R.selAtO laws u' p) := by
  subst h
  exact H ℓ hc

/-- **The dichotomy of the gate of a crossing wrap by one letter** (Lemma 14.51): let the identity `eP` of the port
have the value `1`, and let the crossings `χ` see only the readers of their input, the port word being read at some
positions `oP` and the letter at some slot `n`, and factor or be killed, for the readers of their output reading the
letter at `i` and the port word at `o'`. Then the readers of the output of the gate (the letter at `i`, the port word
at `o'`, the dual letter at `j`) factor through its value or kill it. -/
theorem gateXE_dich {w up : List (Fin R.letters)} {a a' : Fin R.letters} (eP : OExpr R.signature w w)
    (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (chiE : OExpr R.signature (w ++ [a]) ([a] ++ up))
    (heP : ∀ ℓP, R.ConsistentNode laws eP ℓP → R.unitOf laws eP ℓP = 1) (i j : ℕ) (o' : ℕ → Option ℕ)
    (hχ : ∀ ℓχ, R.ConsistentNode laws chiE ℓχ → ∃ (oP : ℕ → Option ℕ) (n : ℕ),
      LayerOK (R.selAtO laws ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o')) (R.unitOf laws chiE ℓχ)
        (R.selAtO laws (w ++ [a]) (R.appendPosO w oP (optPos [some n]))))
    (ℓ : Expr.Labels R.Perms R.readerCount
      (Section14Record.gateXE eP (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) chiE))
    (hc : R.ConsistentNode laws
      (Section14Record.gateXE eP (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) chiE) ℓ) :
    Dich (R.selAtO laws (([a] ++ up) ++ [a']) (R.appendPosO ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o')
        (optPos [some j])))
      (R.unitOf laws (Section14Record.gateXE eP (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) chiE) ℓ) := by
  classical
  have e := R.unitOf_comp laws (Expr.tensor eP (Expr.comp cupT (readsOn (S := R.signature) [a, a'])))
    (castSource (List.append_assoc w [a] [a']) (Expr.tensor chiE (Expr.id [a']))) ℓ hc
  erw [e]
  obtain ⟨p, ⟨oP, n, rfl⟩, hL⟩ := castSource_exists_layerOK laws (List.append_assoc w [a] [a'])
    (Expr.tensor chiE (Expr.id [a']))
    (R.selAtO laws (([a] ++ up) ++ [a']) (R.appendPosO ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o')
      (optPos [some j])))
    (fun p => ∃ (oP : ℕ → Option ℕ) (n : ℕ), p = R.appendPosO (w ++ [a]) (R.appendPosO w oP (optPos [some n]))
      (optPos [some j])) ℓ.2.2 hc.2.1 (fun ℓe hce => by
        obtain ⟨oP, n, hχe⟩ := hχ ℓe.2.1 hce.1
        exact ⟨_, ⟨oP, n, rfl⟩, layerOK_tensor_id_right_reads laws chiE [a'] ℓe hce _ _ _ hχe⟩)
  refine dich_comp hL ?_
  -- the first layer: the read cup beside the readers of the port
  have hpos : R.selAtO laws (w ++ ([a] ++ [a'])) (R.appendPosO (w ++ [a]) (R.appendPosO w oP (optPos [some n]))
      (optPos [some j])) = R.selAtO laws (w ++ [a, a']) (R.appendPosO w oP (optPos [some n, some j])) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    simp only [List.length_append, List.length_cons, List.length_nil] at hk
    simp only [RecordDatum.appendPosO, List.length_append, List.length_cons, List.length_nil]
    by_cases h1 : k < w.length
    · simp [h1, show k < w.length + 1 by omega]
    · by_cases h2 : k = w.length
      · subst h2; simp [optPos]
      · have h3 : k = w.length + 1 := by omega
        subst h3; simp [optPos]
  rw [hpos, R.unitOf_tensor_one_left laws eP _ ℓ.2.1 hc.1 (heP _ hc.1.1)]
  exact dich_passOnR_reads laws w oP (optPos [some n, some j]) _
    (dich_readCupT laws cupT hKc hFc ℓ.2.1.2.2 hc.1.2.1 n j)

end Gate

end SymPlGH.Paper.StepsDiscs
