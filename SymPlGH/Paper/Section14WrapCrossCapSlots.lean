module

public import SymPlGH.Paper.Section14WrapCrossChi
public import SymPlGH.Paper.Section14WrapCrossReads

/-!
# The bent crossing of a bare crossing, with the right inverse of the read cap at its slots (Lemma 14.51)

In the proof of Lemma 14.51 the cap of a numbered letter between a summand and its image under the matching is a
nonzero multiple of a coisometry: after the readers of its input at one slot `n` it has a right inverse. The readers
at a slot are those of the reader of that number, which exists only below the number of readers of the letter; so the
right inverse is asked only at the slots of the two letters (`CapRightInvIn`). The layers of the bent crossing use it
only at labels whose two cap readers read one slot, and the slots of a label are slots of its letters, so the bent
crossing of a bare crossing sees only the reader of its input letter and factors under this hypothesis:

* `CapRightInvIn`, `capRightInvIn_of`: the right inverse at the slots of the letters;
* `readsPos_pair_lt_zero`, `readsPos_pair_lt_one`: the slots of a layer of two readers;
* `crossPinv_layer3I`, `crossPinv_fac3I`, `crossPinvX_layerOKI`, `crossPinvX_facI`: the layers and the factoring;
* `crossXFac_crossRightPinvI`: **the colour passing a one-letter port from its left carries the reader of the letter
  and factors**;
* `crossXFac_crossRightPinv_reads`, `crossXFac_crossRightPinv_sigma`: the same at labels whose readers all read the
  number, for any expression equal to this shape up to its words.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section CapSlots

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

open Classical in
/-- **The genuine cap has a right inverse after the readers of its input at a slot of its two letters** (Lemmas 13.23
and 14.51). -/
def CapRightInvIn {y' y : Fin R.letters} (capT : Expr R.signature [y', y] []) : Prop :=
  ∀ (n : ℕ), n < R.readerCount y' → n < R.readerCount y → ∀ (ℓk : Expr.Labels R.Perms R.readerCount capT),
    R.ConsistentNode laws capT ℓk →
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [y', y]) (R.Reg × WordIdx R.letterDim []) L.K,
      R.unitOf laws capT ℓk * R.selAt laws [y', y] (fun _ => n) * Z = 1

variable {laws}

/-- The right inverse at every slot gives it at the slots of the letters. -/
theorem capRightInvIn_of {y' y : Fin R.letters} {capT : Expr R.signature [y', y] []} (h : CapRightInv laws capT) :
    CapRightInvIn laws capT := fun n _ _ ℓk hc => h n ℓk hc

/-- The first slot of a layer of two readers is a slot of its first letter. -/
theorem readsPos_pair_lt_zero {a' a : Fin R.letters}
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) [a', a])) :
    readsPos [a', a] ℓ 0 < R.readerCount a' :=
  ℓ.2.1.2.isLt

/-- The second slot of a layer of two readers is a slot of its second letter. -/
theorem readsPos_pair_lt_one {a' a : Fin R.letters}
    (ℓ : Expr.Labels R.Perms R.readerCount (readsOn (S := R.signature) [a', a])) :
    readsPos [a', a] ℓ 1 < R.readerCount a :=
  ℓ.2.2.2.1.2.isLt

variable (laws)

/-- **The read cap beside the identities of the letter and the colour** (`crossPinv_layer3O`), with the right inverse
of the cap at the slots of its letters. -/
theorem crossPinv_layer3I {a a' c₁ : Fin R.letters} (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInvIn laws capT)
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
  have hU : R.unitOf laws (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ =
      (passOnR (wordPassage (R.refPassage laws) [a]) ((passOnR (wordPassage (R.refPassage laws) [c₁])
        (R.unitOf laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT) ℓ.2.2.2.2)).submatrix
          (catEquiv [c₁] []) (catEquiv [c₁] [a', a]))).submatrix (catEquiv [a] ([c₁] ++ []))
        (catEquiv [a] ([c₁] ++ [a', a])) := by
    rw [R.unitOf_tensor_id_left laws [a] _ ℓ hc, R.unitOf_tensor_id_left laws [c₁] _ ℓ.2.2 hcI]
  by_cases hm : readsPos [a', a] ℓ.2.2.2.2.2.1 0 = readsPos [a', a] ℓ.2.2.2.2.2.1 1
  · obtain ⟨Z, hZ'⟩ := hZ (readsPos [a', a] ℓ.2.2.2.2.2.1 0) (readsPos_pair_lt_zero _)
      (by rw [hm]; exact readsPos_pair_lt_one _) ℓ.2.2.2.2.2.2 hcK.2.1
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
  · refine Or.inr ?_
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

/-- **The read cap beside the identities of the letter and the colour factors** (`crossPinv_fac3O`), its two slots
agreeing, with the right inverse of the cap at the slots of its letters. -/
theorem crossPinv_fac3I {a a' c₁ : Fin R.letters} (capT : Expr R.signature [a', a] [])
    (hZ : CapRightInvIn laws capT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ)
    (hm : readsPos [a', a] ℓ.2.2.2.2.2.1 0 = readsPos [a', a] ℓ.2.2.2.2.2.1 1)
    (Eo : Matrix (R.Reg × WordIdx R.letterDim ([a] ++ ([c₁] ++ [])))
      (R.Reg × WordIdx R.letterDim ([a] ++ ([c₁] ++ []))) L.K) :
    CrossFac Eo (R.unitOf laws (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ) := by
  classical
  have hcI := hc.2.1
  have hcK := hcI.2.1
  have hUK := unitOf_readCapT laws capT ℓ.2.2.2.2 hcK
  obtain ⟨Z, hZ'⟩ := hZ (readsPos [a', a] ℓ.2.2.2.2.2.1 0) (readsPos_pair_lt_zero _)
    (by rw [hm]; exact readsPos_pair_lt_one _) ℓ.2.2.2.2.2.2 hcK.2.1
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
  exact crossFac_of_rightInv ⟨W, hW⟩

/-- **The bent crossing of a bare crossing sees only the reader of its input letter, and factors or is killed**
(`crossPinvX_layerOKB`), with the right inverse of the cap at the slots of its letters. -/
theorem crossPinvX_layerOKI {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInvIn laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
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
  have L3 := crossPinv_layer3I laws capT hK hZ hF ℓ.2.2.2.2 hcC i kc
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

/-- **The bent crossing of a bare crossing factors at matched slots** (`crossPinvX_facB`), with the right inverse of
the cap at the slots of its letters. -/
theorem crossPinvX_facI {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInvIn laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)))
    (hc : R.ConsistentNode laws (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ) (i : ℕ) (kc : Option ℕ)
    (hu0 : readsPos [a, a'] ℓ.2.1.2.1.2.2 0 = i) (hu1 : readsPos [a, a'] ℓ.2.1.2.1.2.2 1 = i)
    (hk0 : readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 0 = i) (hk1 : readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 1 = i) :
    CrossFac (R.selAtO laws ([a] ++ ([c₁] ++ [])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [kc]) (fun _ => none))))
      (R.unitOf laws (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E
        (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ) := by
  classical
  set rp := readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 with hrp
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  have L3 := crossPinv_layer3I laws capT hK hZ hF ℓ.2.2.2.2 hcC i kc
  have L2 := crossPinv_layer2B laws E ℓ.2.2.2.1 hcB hFE hsqX hWX i kc (rp 0) (rp 1)
  have F3 := crossPinv_fac3I laws capT hZ ℓ.2.2.2.2 hcC (hk0.trans hk1.symm)
    (R.selAtO laws ([a] ++ ([c₁] ++ [])) (R.appendPosO [a] (optPos [some i])
      (R.appendPosO [c₁] (optPos [kc]) (fun _ => none))))
  have F1 := crossPinv_fac1 laws cupT hFc ℓ.2.1 hc.1 i (rp 1) hu0 hu1
  have e32 : R.selAtO laws ([a] ++ ([c₁] ++ [a', a])) (R.appendPosO [a] (optPos [some i])
      (R.appendPosO [c₁] (optPos [kc]) (fun k => some (rp k)))) =
      R.selAtO laws ([a] ++ ([c₁, a'] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁, a'] (optPos [kc, some (rp 0)]) (optPos [some (rp 1)]))) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    simp at hk; omega
  have e21 : R.selAtO laws ([a] ++ ([a', c] ++ [a])) (R.appendPosO [a] (optPos [some i])
      (R.appendPosO [a', c] (optPos [some (rp 0), none]) (optPos [some (rp 1)]))) =
      R.selAtO laws ([a, a'] ++ ([c] ++ [a])) (R.appendPosO [a, a'] (optPos [some i, some i])
        (R.appendPosO [c] (optPos [none]) (optPos [some (rp 1)]))) := by
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos, hk0]
  rw [e32] at L3
  rw [e21] at L2
  have F2 := crossPinv_fac2B laws E ℓ.2.2.2.1 hcB hWX (R.selAtO laws ([a] ++ ([c₁, a'] ++ [a]))
    (R.appendPosO [a] (optPos [some i]) (R.appendPosO [c₁, a'] (optPos [kc, some (rp 0)]) (optPos [some (rp 1)]))))
  unfold Section14Record.crossPinvX
  rw [R.unitOf_comp laws _ _ ℓ hc]
  have L32 := layerOK_comp L3 L2
  erw [R.unitOf_comp laws _ _ ℓ.2.2 hc.2.1]
  exact crossFac_comp L32.1 (crossFac_comp L3.1 F3 F2) F1

variable {laws}

/-- **The colour passing a one-letter port from its left, as the bent crossing of a bare crossing**
(`crossXFac_crossRightPinv`), with the right inverse of the cap at the slots of its letters: at a label whose two
readers of the read cup and two readers of the read cap read `j`, it carries the reader of the letter at `j` from its
last input letter to its first output letter, and these readers factor through it. -/
theorem crossXFac_crossRightPinvI {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInvIn laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    {ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossRightX (Section14Record.crossPinvX
      (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)))}
    (hc : R.ConsistentNode laws (Section14Record.crossRightX (Section14Record.crossPinvX
      (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ)
    (j : ℕ)
    (hu0 : readsPos [a, a'] ℓ.2.1.2.1.2.1.2.1.2.2 0 = j) (hu1 : readsPos [a, a'] ℓ.2.1.2.1.2.1.2.1.2.2 1 = j)
    (hk0 : readsPos [a', a] ℓ.2.1.2.1.2.2.2.2.2.2.2.2.2.1 0 = j)
    (hk1 : readsPos [a', a] ℓ.2.1.2.1.2.2.2.2.2.2.2.2.2.1 1 = j) :
    CrossXFac laws (optPos [none, some j]) (optPos [some j, none])
      (Section14Record.crossRightX (Section14Record.crossPinvX
        (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E
        (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ := by
  unfold Section14Record.crossRightX at hc ⊢
  have hcP := hc.1.1
  have hL := crossPinvX_layerOKI laws cupT hKc hFc E hFE hsqX hWX capT hK hZ hF ℓ.2.1.2.1 hcP j none
  have hFP := crossPinvX_facI laws cupT hKc hFc E hFE hsqX hWX capT hK hZ hF ℓ.2.1.2.1 hcP j none hu0 hu1 hk0 hk1
  rw [hk1] at hL
  have hP : CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) _ ℓ.2.1.2.1 := by
    refine crossXFac_congr (fun k hk => ?_) (fun k hk => ?_) ⟨hL.1, hFP⟩
    · rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    · rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have h1 := crossXFac_tensor_one_right hc.1 (R.unitOf_id laws [] _ hc.1.2.1) hP
  have h2 : CrossXFac laws (R.appendPosO ([a] ++ ([c₁] ++ [])) (optPos [some j, none]) (fun _ => none))
      (optPos [some j, none])
      (castSource (rfl : [a] ++ [c₁] = ([a] ++ ([c₁] ++ [])) ++ []) (Expr.tensor (Expr.id [a]) (Expr.id [c₁])))
      ℓ.2.2 := by
    have hv : R.unitOf laws (castSource (rfl : [a] ++ [c₁] = ([a] ++ ([c₁] ++ [])) ++ [])
        (Expr.tensor (Expr.id [a]) (Expr.id [c₁]))) ℓ.2.2 = 1 := unitOf_id_id_eq_one [a] [c₁] _ hc.2.1
    refine crossXFac_of_square ?_ ⟨1, by rw [hv, Matrix.mul_one]⟩
    rw [hv, Matrix.one_mul, Matrix.mul_one]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  refine crossXFac_congr (fun k hk => ?_) (fun k _ => rfl) (crossXFac_comp hc h1 h2)
  rcases k with _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]

open Section14Record in
/-- **The colour passing a one-letter port from its left, at labels whose readers all read the number** `j`. -/
theorem crossXFac_crossRightPinv_reads {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInvIn laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    (j : ℕ) :
    ∀ ℓ, R.ConsistentNode laws (crossRightX (crossPinvX
        (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ →
      CrossAllReads j (crossRightX (crossPinvX
        (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ →
      CrossXFac laws (optPos [none, some j]) (optPos [some j, none])
        (crossRightX (crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E
          (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ := by
  intro ℓ hc hr
  have hP := (crossAllReads_tensor (crossAllReads_comp hr).1).1
  have hcupR := (crossAllReads_comp (crossAllReads_tensor (crossAllReads_comp hP).1).1).2
  have hT := (crossAllReads_comp (crossAllReads_castSource _ (crossAllReads_comp hP).2 _ HEq.rfl)).2
  have hcapR := (crossAllReads_comp (crossAllReads_tensor (crossAllReads_tensor
    (crossAllReads_castSource _ hT _ HEq.rfl)).2).2).1
  exact crossXFac_crossRightPinvI cupT hKc hFc E hFE hsqX hWX capT hK hZ hF hc j
    (crossAllReads_readsPos _ _ hcupR 0 (by simp)) (crossAllReads_readsPos _ _ hcupR 1 (by simp))
    (crossAllReads_readsPos _ _ hcapR 0 (by simp)) (crossAllReads_readsPos _ _ hcapR 1 (by simp))

/-- Two expressions with the same words equal up to their words are equal. -/
theorem eq_of_sigma_eq {n : ℕ} {S : CouponSignature n} {u v : List (Fin n)} {e e' : OExpr S u v}
    (h : (⟨u, v, e⟩ : Σ u v, OExpr S u v) = ⟨u, v, e'⟩) : e = e' := by
  simpa using h

open Section14Record in
/-- **The colour passing a one-letter port from its left, up to its words** (Lemma 14.51): an expression `crossRightX
pinv` whose bent crossing is, up to its words, `crossPinvX rc E rk` with the read cup `rc` and the read cap `rk` equal
up to their words to a genuine cup and a genuine cap read at their output and input, carries at labels whose readers
all read `j` the reader of the letter at `j` from its last input letter to its first output letter, and these readers
factor through it. -/
theorem crossXFac_crossRightPinv_sigma {a c c₁ a₂ a₂' c₂ c₂₁ b b' d d' : Fin R.letters}
    (pinv : OExpr R.signature ([] ++ ([c] ++ [a])) ([a] ++ ([c₁] ++ [])))
    (rc : OExpr R.signature [] [a₂, a₂']) (E : OExpr R.signature [a₂', c₂] [c₂₁, a₂'])
    (rk : OExpr R.signature [a₂', a₂] [])
    (hp : (⟨_, _, pinv⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, crossPinvX rc E rk⟩)
    (cupT : Expr R.signature [] [b, b'])
    (hrc : (⟨_, _, rc⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, Expr.comp cupT (readsOn (S := R.signature) [b, b'])⟩)
    (capT : Expr R.signature [d', d] [])
    (hrk : (⟨_, _, rk⟩ : Σ u v, OExpr R.signature u v) = ⟨_, _, Expr.comp (readsOn (S := R.signature) [d', d]) capT⟩)
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [d', d] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInvIn laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [d', d]) capT))
    (j : ℕ) :
    ∀ ℓ, R.ConsistentNode laws (crossRightX pinv) ℓ → CrossAllReads j (crossRightX pinv) ℓ →
      CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) (crossRightX pinv) ℓ := by
  have h1 : [a₂, a₂'] = [b, b'] := congrArg (fun s => s.2.1) hrc
  simp only [List.cons.injEq, and_true] at h1
  obtain ⟨rfl, rfl⟩ := h1
  obtain rfl := eq_of_sigma_eq hrc
  have h2 : [a₂', a₂] = [d', d] := congrArg Sigma.fst hrk
  simp only [List.cons.injEq, and_true] at h2
  obtain ⟨rfl, rfl⟩ := h2
  obtain rfl := eq_of_sigma_eq hrk
  have h3 : [] ++ ([c] ++ [a]) = [] ++ ([c₂] ++ [a₂]) := congrArg Sigma.fst hp
  simp only [List.nil_append, List.cons_append, List.cons.injEq, and_true] at h3
  obtain ⟨rfl, rfl⟩ := h3
  have h4 : [a] ++ ([c₁] ++ []) = [a] ++ ([c₂₁] ++ []) := congrArg (fun s => s.2.1) hp
  simp only [List.nil_append, List.cons_append, List.append_nil, List.cons.injEq, and_true, true_and] at h4
  subst h4
  obtain rfl := eq_of_sigma_eq hp
  exact crossXFac_crossRightPinv_reads cupT hKc hFc E hFE hsqX hWX capT hK hZ hF j

end CapSlots

end SymPlGH.Paper.StepsDiscs
