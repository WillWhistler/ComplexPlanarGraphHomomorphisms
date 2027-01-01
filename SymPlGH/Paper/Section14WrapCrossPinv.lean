module

public import SymPlGH.Paper.Section14WrapGateChain
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesCap
public import SymPlGH.Paper.Section14PlusDiscRuleShapesC2CrossLeavesExpand

/-!
# The layers of the bent read crossing (Lemma 14.51, the crossing wraps of `D⁺`)

The colour passing a letter of the port from its left at `D⁺` is the bent crossing `crossPinvX rc E rk`: the read cup
of the letter, the read crossing of the colour with the dual letter, and the read cap of the letter. Its layers see
only the readers of their inputs and factor or are killed (`LayerOK`), the slots being those fixed by the readers of
the labels:

* `crossPinv_layer3`, `crossPinv_layer2`, `crossPinv_layer1`: the read cap, the read crossing and the read cup beside
  identities;
* `crossPinvX_layerOK`: the bent read crossing.

The read cap has a right inverse at matched slots (`CapRightInv`), the input of the layers at the far letter.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Evaluation.Odd.Record

open Matrix
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Tools

variable {K : Type} [CommRing K] {α β : Type} [Fintype α] [Fintype β]

/-- **A layer squaring the readers into readers absorbed by the output readers** sees only the readers of its input. -/
theorem layerOK_of_square_absorb {Eo Eo' : Matrix α α K} {V : Matrix α β K} {Em : Matrix β β K}
    (hsq : V * Em = Eo' * V) (habs : Eo * Eo' = Eo) (hd : Dich Eo V) : LayerOK Eo V Em :=
  ⟨by rw [Matrix.mul_assoc, hsq, ← Matrix.mul_assoc, habs], hd⟩

/-- **A map with a right inverse is factored by every reading.** -/
theorem dich_of_rightInv [DecidableEq α] {Eo : Matrix α α K} {V : Matrix α β K} (hW : ∃ W : Matrix β α K, V * W = 1) :
    Dich Eo V := by
  obtain ⟨W, hW⟩ := hW
  exact Or.inl ⟨W, by rw [hW, Matrix.mul_one]⟩

/-- **Readers after a map with a right inverse**: factored when the output readers absorb them, killed when they kill
them. -/
theorem dich_of_reads_rightInv [DecidableEq α] {Eo Rd : Matrix α α K} {V V' : Matrix α β K} (hV : V = Rd * V')
    (hW : ∃ W : Matrix β α K, V' * W = 1) (h : Eo * Rd = Eo ∨ Eo * Rd = 0) : Dich Eo V := by
  obtain ⟨W, hW⟩ := hW
  rcases h with h | h
  · exact Or.inl ⟨W, by rw [hV, Matrix.mul_assoc, hW, Matrix.mul_one, h]⟩
  · exact Or.inr (by rw [hV, ← Matrix.mul_assoc, h, Matrix.zero_mul])

end Tools

namespace RecordDatum

variable {L : ExactFieldPresentation} {R : RecordDatum L}

/-- **The readers at positions are the readers at the optional positions that are all present.** -/
theorem selAt_eq_selAtO (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p : ℕ → ℕ),
    R.selAt laws u p = R.selAtO laws u (fun k => some (p k))
  | [], _ => rfl
  | a :: u, p => by
      simp only [selAt, selAtO]
      rw [selAt_eq_selAtO laws u]
      rfl

/-- **Readings agreeing below the length of the word are equal.** -/
theorem selAtO_congr (laws : R.Laws) : ∀ (u : List (Fin R.letters)) (p p' : ℕ → Option ℕ),
    (∀ k < u.length, p k = p' k) → R.selAtO laws u p = R.selAtO laws u p'
  | [], _, _, _ => rfl
  | a :: u, p, p', h => by
      simp only [selAtO]
      rw [h 0 (by simp), selAtO_congr laws u _ _ (fun k hk => h (k + 1) (by simp; omega))]

/-- **A tensor product with a second map of value `1`** has the value `U_f ⊗ I`. -/
theorem unitOf_tensor_one_right (laws : R.Laws) {u v u' : List (Fin R.letters)} (f : Expr R.signature u v)
    (g : Expr R.signature u' u') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g))
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (hg : R.unitOf laws g ℓ.2.2 = 1) :
    R.unitOf laws (Expr.tensor f g) ℓ =
      (firstOnR (R.unitOf laws f ℓ.2.1) (WordIdx R.letterDim u')).submatrix (catEquiv v u') (catEquiv u u') := by
  rw [R.unitOf_tensor laws f g ℓ hc, tensorConj_eq]
  have hid : atUnit (R.regAlgebra laws) (R.termOf laws g ℓ.2.2) = 1 := hg
  have hone : ∀ (Y : Type) [DecidableEq Y],
      onSecond Y (1 : Matrix (R.Reg × WordIdx R.letterDim u') (R.Reg × WordIdx R.letterDim u') L.K) = 1 := by
    intro Y _
    ext ⟨y, p⟩ ⟨y', q⟩
    simp only [onSecond, Matrix.of_apply, Matrix.one_apply, Prod.mk.injEq]
    by_cases h : y = y'
    · subst h; simp
    · simp [h]
  rw [hid, hone, Matrix.mul_one, onFirst_passFirst_eq_firstOnR]

/-- **The identity extension `I_{w₁} ⊗ X ⊗ I_{w₂}` of a map.** -/
def extLR (laws : R.Laws) (w₁ w₂ : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    Matrix (R.Reg × WordIdx R.letterDim (w₁ ++ (v ++ w₂))) (R.Reg × WordIdx R.letterDim (w₁ ++ (u ++ w₂))) L.K :=
  (passOnR (wordPassage (R.refPassage laws) w₁) ((firstOnR X (WordIdx R.letterDim w₂)).submatrix (catEquiv v w₂)
    (catEquiv u w₂))).submatrix (catEquiv w₁ (v ++ w₂)) (catEquiv w₁ (u ++ w₂))

theorem extLR_mul (laws : R.Laws) (w₁ w₂ : List (Fin R.letters)) {u v x : List (Fin R.letters)}
    (X : Matrix (R.Reg × WordIdx R.letterDim x) (R.Reg × WordIdx R.letterDim v) L.K)
    (Y : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim u) L.K) :
    R.extLR laws w₁ w₂ X * R.extLR laws w₁ w₂ Y = R.extLR laws w₁ w₂ (X * Y) := by
  unfold extLR
  rw [Matrix.submatrix_mul_equiv, passOnR_mul, Matrix.submatrix_mul_equiv, firstOnR_mul]

theorem extLR_one (laws : R.Laws) (w₁ w₂ v : List (Fin R.letters)) :
    R.extLR laws w₁ w₂ (1 : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K) = 1 := by
  unfold extLR
  rw [firstOnR_one, Matrix.submatrix_one_equiv, passOnR_one, Matrix.submatrix_one_equiv]

/-- **The value of `I ⊗ g ⊗ I`** is the identity extension of the value of `g`. -/
theorem unitOf_tensor_id_id (laws : R.Laws) (w₁ w₂ : List (Fin R.letters)) {u v : List (Fin R.letters)}
    (g : Expr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w₁) (Expr.tensor g (Expr.id w₂))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w₁) (Expr.tensor g (Expr.id w₂))) ℓ) :
    R.unitOf laws (Expr.tensor (Expr.id w₁) (Expr.tensor g (Expr.id w₂))) ℓ =
      R.extLR laws w₁ w₂ (R.unitOf laws g ℓ.2.2.2.1) := by
  rw [R.unitOf_tensor_id_left laws w₁ _ ℓ hc, R.unitOf_tensor_id_right laws g w₂ ℓ.2.2 hc.2.1]
  rfl

/-- **The identity extension of readers** is the reading of the extended word with the identities unread. -/
theorem extLR_selAtO (laws : R.Laws) (w₁ w₂ v : List (Fin R.letters)) (q : ℕ → Option ℕ) :
    R.extLR laws w₁ w₂ (R.selAtO laws v q) =
      R.selAtO laws (w₁ ++ (v ++ w₂)) (R.appendPosO w₁ (fun _ => none) (R.appendPosO v q (fun _ => none))) := by
  rw [R.selAtO_append_none_left laws, R.selAtO_append_none_right laws]
  unfold extLR
  rw [firstOnR_eq_firstOn, passOnR_eq_passOn]

end RecordDatum

end SymPlGH.Evaluation.Odd.Record

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)

section CrossPinv

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

open Classical in
/-- **The genuine cap has a right inverse after the readers of its input at one slot** (Lemmas 13.23 and 14.51: the
cap of a numbered letter between a summand and its image is a nonzero multiple of a coisometry). -/
def CapRightInv {y' y : Fin R.letters} (capT : Expr R.signature [y', y] []) : Prop :=
  ∀ (n : ℕ) (ℓk : Expr.Labels R.Perms R.readerCount capT), R.ConsistentNode laws capT ℓk →
    ∃ Z : Matrix (R.Reg × WordIdx R.letterDim [y', y]) (R.Reg × WordIdx R.letterDim []) L.K,
      R.unitOf laws capT ℓk * R.selAt laws [y', y] (fun _ => n) * Z = 1

/-- **The read cap beside the identities of the letter and the colour** `[a] ++ ([c₁] ++ [a', a]) → [a] ++ ([c₁] ++ [])`
(the last layer of the bent read crossing): it squares the readers of the letter at `i`, of the colour at `kc` and of
the read cap at its slots into the readers of the letter and the colour, and it factors (the slots of the read cap
agreeing, by the right inverse of the cap) or vanishes (by the kill of the cap). -/
theorem crossPinv_layer3 {a a' c₁ : Fin R.letters} (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInv laws capT)
    (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [a])
      (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ) (i kc : ℕ) :
    LayerOK (R.selAtO laws ([a] ++ ([c₁] ++ [])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [some kc]) (fun _ => none))))
      (R.unitOf laws (Expr.tensor (Expr.id [a])
        (Expr.tensor (Expr.id [c₁]) (Expr.comp (readsOn (S := R.signature) [a', a]) capT))) ℓ)
      (R.selAtO laws ([a] ++ ([c₁] ++ [a', a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [some kc]) (fun k => some (readsPos [a', a] ℓ.2.2.2.2.2.1 k))))) := by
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
    (R.unitOf_id_square laws [c₁] _ hcI.1 (optPos [some kc])) sqK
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

/-- **The read crossing beside the identities of the letter** `[a] ++ ([a', c] ++ [a]) → [a] ++ ([c₁, a'] ++ [a])`
(the middle layer of the bent read crossing): when the value of the read crossing is the reader of the colour at `kE`
after a map carrying the reader of the travelling letter and having a right inverse, it squares the readers into
readers absorbed by the output readers, and it factors (the colour read at `kc = kE`) or vanishes (`kc ≠ kE`). -/
theorem crossPinv_layer2 {a a' c c₁ : Fin R.letters} (E : Expr R.signature [a', c] [c₁, a'])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ)
    (hFE : ForcedR R laws E) (kE : ℕ)
    (UX : Matrix (R.Reg × WordIdx R.letterDim [c₁, a']) (R.Reg × WordIdx R.letterDim [a', c]) L.K)
    (hE : R.unitOf laws E ℓ.2.2.2.1 = R.selAtO laws [c₁, a'] (optPos [some kE, none]) * UX)
    (hsqX : ∀ n, UX * R.selAtO laws [a', c] (optPos [some n, none]) = R.selAtO laws [c₁, a'] (optPos [none, some n]) * UX)
    (hWX : ∃ W : Matrix (R.Reg × WordIdx R.letterDim [a', c]) (R.Reg × WordIdx R.letterDim [c₁, a']) L.K,
      UX * W = 1) (i kc n r : ℕ) :
    LayerOK (R.selAtO laws ([a] ++ ([c₁, a'] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁, a'] (optPos [some kc, some n]) (optPos [some r]))))
      (R.unitOf laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ)
      (R.selAtO laws ([a] ++ ([a', c] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [a', c] (optPos [some n, none]) (optPos [some r])))) := by
  classical
  have hsqE : R.unitOf laws E ℓ.2.2.2.1 * R.selAtO laws [a', c] (optPos [some n, none]) =
      R.selAtO laws [c₁, a'] (optPos [none, some n]) * R.unitOf laws E ℓ.2.2.2.1 := by
    rw [hE, Matrix.mul_assoc, hsqX n, ← Matrix.mul_assoc, ← Matrix.mul_assoc,
      R.selAtO_comm laws [c₁, a'] (optPos [some kE, none]) (optPos [none, some n])]
  have sqI := R.unitOf_tensor_square laws E (Expr.id [a]) ℓ.2.2 hc.2.1
    (forced_topLabel (R := R) (laws := laws) (Expr.id [a]) trivial _ hc.2.1.2.1) hsqE
    (R.unitOf_id_square laws [a] _ hc.2.1.2.1 (optPos [some r]))
  have sq := R.unitOf_tensor_square laws (Expr.id [a]) (Expr.tensor E (Expr.id [a])) ℓ hc
    (forcedR_topLabel (R := R) (laws := laws) (Expr.tensor E (Expr.id [a]))
      (And.intro hFE trivial : ForcedR R laws (Expr.tensor E (Expr.id [a]))) _ hc.2.1)
    (R.unitOf_id_square laws [a] _ hc.1 (optPos [some i])) sqI
  refine layerOK_of_square_absorb sq (R.selAtO_absorb laws _ _ _ fun k hk => ?_) ?_
  · rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  · have hU : R.unitOf laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ =
        R.extLR laws [a] [a] (R.selAtO laws [c₁, a'] (optPos [some kE, none])) * R.extLR laws [a] [a] UX := by
      rw [R.unitOf_tensor_id_id laws [a] [a] E ℓ hc, hE, R.extLR_mul laws]
    obtain ⟨W, hW⟩ := hWX
    refine dich_of_reads_rightInv hU ⟨R.extLR laws [a] [a] W, by rw [R.extLR_mul laws, hW, R.extLR_one laws]⟩ ?_
    rw [R.extLR_selAtO laws]
    by_cases hk : kc = kE
    · subst hk
      refine Or.inl (R.selAtO_absorb laws _ _ _ fun k hk' => ?_)
      rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
    · refine Or.inr (R.selAtO_mul_selAtO_eq_zero laws _ _ _ 1 (by simp) kc kE ?_ ?_ hk)
      · simp [RecordDatum.appendPosO, optPos]
      · simp [RecordDatum.appendPosO, optPos]

/-- **The read cup beside the identities of the colour and the letter** `[] ++ ([c] ++ [a]) → [a, a'] ++ ([c] ++ [a])`
(the first layer of the bent read crossing): it squares the readers of the input letter into readers absorbed by the
output readers, and it factors (the readers of the output at the slots of the read cup, these slots agreeing) or
vanishes. -/
theorem crossPinv_layer1 {a a' c : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      (Expr.tensor (Expr.id [c]) (Expr.id [a]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      (Expr.tensor (Expr.id [c]) (Expr.id [a]))) ℓ) (i n r : ℕ) :
    LayerOK (R.selAtO laws ([a, a'] ++ ([c] ++ [a])) (R.appendPosO [a, a'] (optPos [some i, some n])
        (R.appendPosO [c] (optPos [none]) (optPos [some r]))))
      (R.unitOf laws (Expr.tensor (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
        (Expr.tensor (Expr.id [c]) (Expr.id [a]))) ℓ)
      (R.selAtO laws ([] ++ ([c] ++ [a])) (R.appendPosO [] (fun _ => none)
        (R.appendPosO [c] (optPos [none]) (optPos [some r])))) := by
  classical
  have hcg := hc.2.1
  have tg := forced_topLabel (R := R) (laws := laws) (Expr.tensor (Expr.id [c]) (Expr.id [a]))
    (And.intro trivial trivial : Forced R laws (Expr.tensor (Expr.id [c]) (Expr.id [a]))) _ hcg
  have sqg := R.unitOf_tensor_square laws (Expr.id [c]) (Expr.id [a]) ℓ.2.2 hcg
    (forced_topLabel (R := R) (laws := laws) (Expr.id [a]) trivial _ hcg.2.1)
    (R.unitOf_id_square laws [c] _ hcg.1 (optPos [none])) (R.unitOf_id_square laws [a] _ hcg.2.1 (optPos [some r]))
  have sq := R.unitOf_tensor_square laws _ _ ℓ hc tg (R.unitOf_none_square laws _ ℓ.2.1) sqg
  refine layerOK_of_square_absorb sq (R.selAtO_absorb laws _ _ _ fun k hk => ?_) ?_
  · rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  -- the value of the layer
  have hg1 : R.unitOf laws (Expr.tensor (Expr.id [c]) (Expr.id [a])) ℓ.2.2 = 1 := by
    rw [R.unitOf_tensor_id_left laws [c] (Expr.id [a]) ℓ.2.2 hcg, R.unitOf_id laws [a] _ hcg.2.1, passOnR_one,
      Matrix.submatrix_one_equiv]
  rw [R.unitOf_tensor_one_right laws _ _ ℓ hc hg1, R.selAtO_append laws]
  set Sp := R.selAtO laws [a, a'] (optPos [some i, some n]) with hSp
  set Sq := R.selAtO laws ([c] ++ [a]) (R.appendPosO [c] (optPos [none]) (optPos [some r])) with hSq
  have hcomm : firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq =
      passOn (wordPassage (R.refPassage laws) [a, a']) Sq * firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) [a, a']) (R.selAtO_rightLin laws _ _)
      (fun x => R.selAtO_leftLinear laws _ _ x)
  -- the dichotomy of the read cup
  have hUc := unitOf_readCupT laws cupT ℓ.2.1 hc.1
  set rp := readsPos [a, a'] ℓ.2.1.2.2 with hrp
  have hd : Dich Sp (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ.2.1) := by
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
        · obtain ⟨Z, hZ⟩ := hFc (rp 0) ℓ.2.1.2.1 hc.1.1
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
          have hk := hKc (rp 0) (rp 1) hm ℓ.2.1.2.1 hc.1.1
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
  rcases hd with ⟨Z, hZ⟩ | hk
  · have core : (firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq) *
        (firstOnR (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ.2.1)
          (WordIdx R.letterDim ([c] ++ [a])) * firstOnR Z (WordIdx R.letterDim ([c] ++ [a]))) =
        firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq := by
      rw [hcomm, firstOnR_mul, Matrix.mul_assoc, ← firstOnR_eq_firstOn, firstOnR_mul, hZ]
    refine Or.inl ⟨(firstOnR Z (WordIdx R.letterDim ([c] ++ [a]))).submatrix (catEquiv [] ([c] ++ [a]))
      (catEquiv [a, a'] ([c] ++ [a])), ?_⟩
    rw [Matrix.submatrix_mul_equiv (firstOnR _ _) (firstOnR Z _), Matrix.submatrix_mul_equiv, core]
  · have core : (firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq) *
        firstOnR (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ.2.1)
          (WordIdx R.letterDim ([c] ++ [a])) = 0 := by
      rw [hcomm, Matrix.mul_assoc, ← firstOnR_eq_firstOn, firstOnR_mul, hk]
      have hz : firstOnR (0 : Matrix (R.Reg × WordIdx R.letterDim [a, a']) (R.Reg × WordIdx R.letterDim []) L.K)
          (WordIdx R.letterDim ([c] ++ [a])) = 0 := by
        ext p q
        simp [firstOnR]
      rw [hz, Matrix.mul_zero]
    refine Or.inr ?_
    rw [Matrix.submatrix_mul_equiv, core]
    simp

/-- **The bent read crossing sees only the reader of its input letter, and factors or is killed** (Lemma 14.51, the
colour passing a letter of the port from its left at `D⁺`): for the readers of its output letter at `i` and of the
colour at `kc`, the input reader being that of the letter at the slot read by the read cap. -/
theorem crossPinvX_layerOK {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hE : ∀ ℓE, R.ConsistentNode laws E ℓE → ∃ (kE : ℕ)
      (UX : Matrix (R.Reg × WordIdx R.letterDim [c₁, a']) (R.Reg × WordIdx R.letterDim [a', c]) L.K),
      R.unitOf laws E ℓE = R.selAtO laws [c₁, a'] (optPos [some kE, none]) * UX ∧
      (∀ n, UX * R.selAtO laws [a', c] (optPos [some n, none]) = R.selAtO laws [c₁, a'] (optPos [none, some n]) * UX) ∧
      ∃ W : Matrix (R.Reg × WordIdx R.letterDim [a', c]) (R.Reg × WordIdx R.letterDim [c₁, a']) L.K, UX * W = 1)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInv laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)))
    (hc : R.ConsistentNode laws (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      E (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ) (i kc : ℕ) :
    LayerOK (R.selAtO laws ([a] ++ ([c₁] ++ [])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁] (optPos [some kc]) (fun _ => none))))
      (R.unitOf laws (Section14Record.crossPinvX (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) E
        (Expr.comp (readsOn (S := R.signature) [a', a]) capT)) ℓ)
      (R.selAtO laws ([] ++ ([c] ++ [a])) (R.appendPosO [] (fun _ => none)
        (R.appendPosO [c] (optPos [none]) (optPos [some (readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 1)])))) := by
  classical
  set rp := readsPos [a', a] ℓ.2.2.2.2.2.2.2.2.2.1 with hrp
  have hcB := hc.2.1.1
  have hcC := hc.2.1.2.1
  obtain ⟨kE, UX, hUE, hsqX, hWX⟩ := hE _ hcB.2.1.1
  have L3 := crossPinv_layer3 laws capT hK hZ hF ℓ.2.2.2.2 hcC i kc
  have L2 := crossPinv_layer2 laws E ℓ.2.2.2.1 hcB hFE kE UX hUE hsqX hWX i kc (rp 0) (rp 1)
  have L1 := crossPinv_layer1 laws cupT hKc hFc ℓ.2.1 hc.1 i (rp 0) (rp 1)
  have e32 : R.selAtO laws ([a] ++ ([c₁] ++ [a', a])) (R.appendPosO [a] (optPos [some i])
      (R.appendPosO [c₁] (optPos [some kc]) (fun k => some (rp k)))) =
      R.selAtO laws ([a] ++ ([c₁, a'] ++ [a])) (R.appendPosO [a] (optPos [some i])
        (R.appendPosO [c₁, a'] (optPos [some kc, some (rp 0)]) (optPos [some (rp 1)]))) := by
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

end CrossPinv

end SymPlGH.Paper.StepsDiscs
