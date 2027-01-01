module

public import SymPlGH.Paper.Section14WrapTensorReads

/-!
# The layers of the bent crossing with a bare crossing (Lemma 14.51, the crossing wraps of `D⁺`)

The crossings of the table of the expansion of `D⁺` are the bare crossing coupons: they carry the reader of the
travelling letter from their first input letter to their last output letter and have a right inverse (Lemma 14.51:
the crossings are unitary and respect the numbered parts number by number); the colour is summed. The bent crossing
`crossPinvX rc E rk` of such a crossing sees only the reader of its input letter and factors or is killed, for the
readers of its output letter at `i` and of its output colour at any optional position `kc`:

* `crossPinv_layer3O`: the read cap beside the identities of the letter and the colour, the colour read at `kc`;
* `crossPinv_layer2B`: the bare crossing beside the identities of the letter;
* `crossPinvX_layerOKB`: **the bent crossing of a bare crossing**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section CrossPinvBare

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The read cap beside the identities of the letter and the colour**, the colour read at an optional position
`kc`: as `crossPinv_layer3`. -/
theorem crossPinv_layer3O {a a' c₁ : Fin R.letters} (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInv laws capT)
    (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ) (i : ℕ) (kc : Option ℕ) :
    LayerOK (R.selAtO laws ([a] ++ ([c₁] ++ [])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [kc]) (fun _ => none))))
      (R.unitOf laws (Expr.tensor (Expr.id [a])
        (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ)
      (R.selAtO laws ([a] ++ ([c₁] ++ [a', a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [kc]) (fun k => some (readsPos [a', a] ℓ.2.2.2.2.2.1 k))))) := by
  classical
  have hcI := hc.2.1
  have hcK := hcI.2.1
  have tI : R.topLabel (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ.2.2 = 1 :=
    forcedR_topLabel (R := R) (laws := laws)
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
      (And.intro trivial hF : ForcedR R laws (Expr.tensor (Expr.id [c₁])
      (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) _ hcI
  have tK : R.topLabel (Expr.comp (readsOn (S := R.signature) [a', a]) capT) ℓ.2.2.2.2 = 1 :=
    forcedR_topLabel (R := R) (laws := laws) _ hF _ hcK
  have hUK := unitOf_readCapT laws capT ℓ.2.2.2.2 hcK
  -- the read cap squares its own readers
  have sqK : R.unitOf laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT) ℓ.2.2.2.2 *
      R.selAtO laws [a', a] (fun k => some (readsPos [a', a] ℓ.2.2.2.2.2.1 k)) =
      R.selAtO laws [] (fun _ => none) * R.unitOf laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT)
        ℓ.2.2.2.2 := by
    rw [hUK, Matrix.mul_assoc, R.selAt_eq_selAtO laws, R.selAtO_absorb laws _ _ _ (fun k _ => Or.inr rfl)]
    simp [RecordDatum.selAtO]
  have sqI := R.unitOf_tensor_square laws (Expr.id [c₁]) _ ℓ.2.2 hcI tK
    (R.unitOf_id_square laws [c₁] _ hcI.1 (optPos [kc])) sqK
  have sq := R.unitOf_tensor_square laws (Expr.id [a]) _ ℓ hc tI
    (R.unitOf_id_square laws [a] _ hc.1 (optPos [some i])) sqI
  refine layerOK_of_square_absorb sq (R.selAtO_absorb laws _ _ _ (fun k _ => Or.inr rfl)) ?_
  -- the dichotomy
  have hU : R.unitOf laws (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ =
      (passOnR (wordPassage (R.refPassage laws) [a]) ((passOnR (wordPassage (R.refPassage laws) [c₁])
        (R.unitOf laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT) ℓ.2.2.2.2)).submatrix
          (catEquiv [c₁] []) (catEquiv [c₁] [a', a]))).submatrix (catEquiv [a] ([c₁] ++ []))
        (catEquiv [a] ([c₁] ++ [a', a])) := by
    rw [R.unitOf_tensor_id_left laws [a] _ ℓ hc, R.unitOf_tensor_id_left laws [c₁] _ ℓ.2.2 hcI]
  by_cases hm : readsPos [a', a] ℓ.2.2.2.2.2.1 0 = readsPos [a', a] ℓ.2.2.2.2.2.1 1
  · -- matched slots: a right inverse
    obtain ⟨Z, hZ'⟩ := hZ (readsPos [a', a] ℓ.2.2.2.2.2.1 0) ℓ.2.2.2.2.2.2 hcK.2.1
    have hsel : R.selAt laws [a', a] (readsPos [a', a] ℓ.2.2.2.2.2.1) =
        R.selAt laws [a', a] (fun _ => readsPos [a', a] ℓ.2.2.2.2.2.1 0) := by
      refine selAt_eq_of_agree laws [a', a] fun k hk => ?_
      rcases k with _ | _ | k
      · rfl
      · exact hm.symm
      · simp at hk
    have hKinv : R.unitOf laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT) ℓ.2.2.2.2 * Z = 1 := by
      rw [hUK, hsel]
      exact hZ'
    obtain ⟨WI, hWI⟩ := R.unitOf_tensor_rightInv laws (Expr.id [c₁]) _ ℓ.2.2 hcI
      (1 : Matrix (R.Reg × WordIdx R.letterDim [c₁]) (R.Reg × WordIdx R.letterDim [c₁]) L.K) Z
      (by rw [R.unitOf_id laws [c₁] _ hcI.1, Matrix.one_mul]) hKinv
    obtain ⟨W, hW⟩ := R.unitOf_tensor_rightInv laws (Expr.id [a]) _ ℓ hc
      (1 : Matrix (R.Reg × WordIdx R.letterDim [a]) (R.Reg × WordIdx R.letterDim [a]) L.K) WI
      (by rw [R.unitOf_id laws [a] _ hc.1, Matrix.one_mul]) hWI
    exact dich_of_rightInv ⟨W, hW⟩
  · -- different slots: the read cap vanishes
    refine Or.inr ?_
    have hK0 : R.unitOf laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT) ℓ.2.2.2.2 = 0 := by
      rw [hUK, selAt_pair_eq_ite laws]
      exact hK _ _ hm _ hcK.2.1
    have h0 : ∀ {B C : Type} [Fintype B] [DecidableEq B] [Fintype C] [DecidableEq C] (w : List (Fin R.letters)),
        passOnR (wordPassage (R.refPassage laws) w) (0 : Matrix (R.Reg × B) (R.Reg × C) L.K) = 0 := by
      intro B C _ _ _ _ w
      have h2 : onSecond (WordIdx R.letterDim w) (0 : Matrix (R.Reg × B) (R.Reg × C) L.K) = 0 := by
        ext ⟨y, p⟩ ⟨y', q⟩
        simp [onSecond]
      unfold passOnR
      rw [h2, Matrix.mul_zero, Matrix.zero_mul]
    have hU0 : R.unitOf laws (Expr.tensor (Expr.id [a])
        (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ = 0 := by
      rw [hU, hK0]
      simp [h0]
    rw [hU0, Matrix.mul_zero]

/-- **The bare crossing beside the identities of the letter** `[a] ++ ([a', c] ++ [a]) → [a] ++ ([c₁, a'] ++ [a])`
(the middle layer of the bent crossing): a crossing carrying the reader of the travelling letter and having a right
inverse squares the readers into readers absorbed by the output readers, the colour read at any optional position
`kc`, and factors. -/
theorem crossPinv_layer2B {a a' c c₁ : Fin R.letters} (E : Expr R.signature [a', c] [c₁, a'])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ)
    (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E) (i : ℕ) (kc : Option ℕ) (n r : ℕ) :
    LayerOK (R.selAtO laws ([a] ++ ([c₁, a'] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁, a'] (optPos [kc, some n]) (optPos [some r]))))
      (R.unitOf laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ)
      (R.selAtO laws ([a] ++ ([a', c] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [a', c] (optPos [some n, none]) (optPos [some r])))) := by
  classical
  have hcE := hc.2.1.1
  have sqI := R.unitOf_tensor_square laws E (Expr.id [a]) ℓ.2.2 hc.2.1
    (forced_topLabel (R := R) (laws := laws) (Expr.id [a]) trivial _ hc.2.1.2.1) (hsqX n _ hcE)
    (R.unitOf_id_square laws [a] _ hc.2.1.2.1 (optPos [some r]))
  have sq := R.unitOf_tensor_square laws (Expr.id [a]) (Expr.tensor E (Expr.id [a])) ℓ hc
    (forcedR_topLabel (R := R) (laws := laws) (Expr.tensor E (Expr.id [a]))
      (And.intro hFE trivial : ForcedR R laws (Expr.tensor E (Expr.id [a]))) _ hc.2.1)
    (R.unitOf_id_square laws [a] _ hc.1 (optPos [some i])) sqI
  refine layerOK_of_square_absorb sq (R.selAtO_absorb laws _ _ _ fun k hk => ?_) ?_
  · rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  · obtain ⟨W, hW⟩ := hWX _ hcE
    refine dich_of_rightInv ⟨R.extLR laws [a] [a] W, ?_⟩
    rw [R.unitOf_tensor_id_id laws [a] [a] E ℓ hc, R.extLR_mul laws, hW, R.extLR_one laws]

/-- **The bent crossing of a bare crossing sees only the reader of its input letter, and factors or is killed**
(Lemma 14.51): for the readers of its output letter at `i` and of the colour at an optional position `kc`, the input
reader being that of the letter at the slot read by the read cap. -/
theorem crossPinvX_layerOKB {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInv laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)))
    (hc : R.ConsistentNode laws (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ) (i : ℕ) (kc : Option ℕ) :
    LayerOK (R.selAtO laws ([a] ++ ([c₁] ++ [])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [kc]) (fun _ => none))))
      (R.unitOf laws (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E
        (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ)
      (R.selAtO laws ([] ++ ([c] ++ [a])) (R.appendPosO [] (fun _ => none)
        (R.appendPosO [c] (optPos [none]) (optPos [some (readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 1)])))) := by
  classical
  set rp := readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 with hrp
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  have L3 := crossPinv_layer3O laws capT hK hZ hF ℓ.2.2.2.2 hcC i kc
  have L2 := crossPinv_layer2B laws E ℓ.2.2.2.1 hcB hFE hsqX hWX i kc (rp 0) (rp 1)
  have L1 := crossPinv_layer1 laws cupT hKc hFc ℓ.2.1 hc.1 i (rp 0) (rp 1)
  have e32 : R.selAtO laws ([a] ++ ([c₁] ++ [a', a])) (R.appendPosO [a] (optPos [some i])
      (R.appendPosO [c₁] (optPos [kc]) (fun k => some (rp k)))) =
      R.selAtO laws ([a] ++ ([c₁, a'] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁, a'] (optPos [kc, some (rp 0)]) (optPos [some (rp 1)]))) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    simp at hk; omega
  have e21 : R.selAtO laws ([a] ++ ([a', c] ++ [a])) (R.appendPosO [a] (optPos [some i])
      (R.appendPosO [a', c] (optPos [some (rp 0), none]) (optPos [some (rp 1)]))) =
      R.selAtO laws ([a, a'] ++ ([c] ++ [a])) (R.appendPosO [a, a'] (optPos [some i, some (rp 0)])
        (R.appendPosO [c] (optPos [none]) (optPos [some (rp 1)]))) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  rw [e32] at L3
  rw [e21] at L2
  unfold Section14Record.crossPinvX
  rw [R.unitOf_comp laws _ _ ℓ hc]
  refine layerOK_comp ?_ L1
  erw [R.unitOf_comp laws _ _ ℓ.2.2 hc.2.1]
  exact layerOK_comp L3 L2

end CrossPinvBare

end SymPlGH.Paper.StepsDiscs
