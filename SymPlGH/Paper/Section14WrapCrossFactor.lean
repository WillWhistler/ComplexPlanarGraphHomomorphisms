module

public import SymPlGH.Paper.Section14WrapGateLayer
public import SymPlGH.Paper.Section14WrapCrossDual

/-!
# The gate of a crossing wrap factors at matched slots (Lemma 14.51)

In the proof of Lemma 14.51 the map `Ω` of a wrap is injective: the cup of a numbered letter between a summand and its
image under the matching is a nonzero multiple of an isometry, and the crossings of the letter with the colour wires
are unitary and respect the numbered parts number by number. Here the readers of the output of the gate of a crossing
wrap by one letter factor through its value (`CrossFac`), when every reader of the letter inside the gate reads the
number of its right end. The layers are those of `gateXE_dich`, `crossPinvX_layerOKB` and `crossDualX`; at matched
slots each layer factors.

* `CrossFac`, `crossFac_comp`, `crossFac_of_rightInv`: factoring readers and their composition along layers;
* `crossFac_tensor_id_right_reads`, `crossFac_passOnR_reads`, `crossFac_tensor_id_left_reads`: the passage of the
  factoring through identities carrying readers;
* `crossFac_readCupT`: the readers of a read cup at its own slots, these slots agreeing;
* `crossPinv_fac1`, `crossPinv_fac2B`, `crossPinv_fac3O`, `crossPinvX_facB`: **the bent crossing of a bare crossing
  factors at matched slots**;
* `crossFac_of_bent`: a bent crossing with the laws of the current factors for the readers of its letter;
* `gateXE_fac`: **the gate factors at matched slots**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Chain

variable {K : Type} [CommRing K] {α β γ : Type} [Fintype α] [Fintype β] [Fintype γ]

/-- **The readers factor through the map**: the left branch of `Dich`. -/
def CrossFac (E : Matrix α α K) (U : Matrix α β K) : Prop :=
  ∃ Z : Matrix β α K, E * (U * Z) = E

theorem CrossFac.dich {E : Matrix α α K} {U : Matrix α β K} (h : CrossFac E U) : Dich E U := Or.inl h

/-- **Factoring passes a layer** seeing only the readers of its input and factoring. -/
theorem crossFac_comp {Eo : Matrix α α K} {V : Matrix α β K} {Em : Matrix β β K} {U : Matrix β γ K}
    (hsq : Eo * V * Em = Eo * V) (hV : CrossFac Eo V) (hU : CrossFac Em U) : CrossFac Eo (V * U) := by
  obtain ⟨W, hW⟩ := hV
  obtain ⟨Z, hZ⟩ := hU
  refine ⟨Z * W, ?_⟩
  calc Eo * (V * U * (Z * W)) = Eo * V * Em * (U * Z) * W := by rw [hsq]; simp only [Matrix.mul_assoc]
    _ = Eo * V * Em * W := by rw [Matrix.mul_assoc (Eo * V) Em, hZ]
    _ = Eo := by rw [hsq, Matrix.mul_assoc, hW]

/-- A map with a right inverse factors every reader. -/
theorem crossFac_of_rightInv [DecidableEq α] {E : Matrix α α K} {U : Matrix α β K}
    (hW : ∃ W : Matrix β α K, U * W = 1) : CrossFac E U := by
  obtain ⟨W, hW⟩ := hW
  exact ⟨W, by rw [hW, Matrix.mul_one]⟩

/-- Factoring passes to readers absorbing the readers. -/
theorem crossFac_of_absorb {E E' : Matrix α α K} {U : Matrix α β K} (habs : E' * E = E') (hd : CrossFac E U) :
    CrossFac E' U := by
  obtain ⟨Z, hZ⟩ := hd
  exact ⟨Z, by rw [← habs, Matrix.mul_assoc, hZ]⟩

end Chain

section Reads

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **Factoring passes a tensor product with an identity second map whose identity carries readers.** -/
theorem crossFac_tensor_id_right_reads {u v : List (Fin R.letters)} (f : Expr R.signature u v)
    (w : List (Fin R.letters)) (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f (Expr.id w)))
    (hc : R.ConsistentNode laws (Expr.tensor f (Expr.id w)) ℓ) (q r : ℕ → Option ℕ)
    (h : CrossFac (R.selAtO laws v q) (R.unitOf laws f ℓ.2.1)) :
    CrossFac (R.selAtO laws (v ++ w) (R.appendPosO v q r)) (R.unitOf laws (Expr.tensor f (Expr.id w)) ℓ) := by
  rw [R.selAtO_append_cat laws, R.unitOf_tensor_id_right laws f w ℓ hc]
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

/-- **Factoring passes a passed map beside readers of the word before it.** -/
theorem crossFac_passOnR_reads (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (r q : ℕ → Option ℕ) (Ug : Matrix (R.Reg × WordIdx R.letterDim v') (R.Reg × WordIdx R.letterDim u') L.K)
    (h : CrossFac (R.selAtO laws v' q) Ug) :
    CrossFac (R.selAtO laws (w ++ v') (R.appendPosO w r q))
      ((passOnR (wordPassage (R.refPassage laws) w) Ug).submatrix (catEquiv w v') (catEquiv w u')) := by
  rw [R.selAtO_append_cat laws]
  obtain ⟨Z, hZ⟩ := h
  refine ⟨(passOnR (wordPassage (R.refPassage laws) w) Z).submatrix (catEquiv w u') (catEquiv w v'), ?_⟩
  rw [Matrix.submatrix_mul_equiv (passOnR _ _) (passOnR _ Z), Matrix.submatrix_mul_equiv]
  congr 1
  rw [passOnR_mul, Matrix.mul_assoc, ← passOnR_eq_passOn, passOnR_mul, hZ]

/-- **Factoring passes a tensor product with an identity first map whose identity carries readers.** -/
theorem crossFac_tensor_id_left_reads (w : List (Fin R.letters)) {u' v' : List (Fin R.letters)}
    (g : Expr R.signature u' v') (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id w) g))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id w) g) ℓ) (r q : ℕ → Option ℕ)
    (h : CrossFac (R.selAtO laws v' q) (R.unitOf laws g ℓ.2.2)) :
    CrossFac (R.selAtO laws (w ++ v') (R.appendPosO w r q)) (R.unitOf laws (Expr.tensor (Expr.id w) g) ℓ) := by
  rw [R.unitOf_tensor_id_left laws w g ℓ hc]
  exact crossFac_passOnR_reads laws w r q _ h

/-- **The readers of the output of a read cup at its own slots factor through it**, the two slots agreeing. -/
theorem crossFac_readCupT {a a' : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp cupT (readsOn (S := R.signature) [a, a'])))
    (hc : R.ConsistentNode laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ) (n : ℕ)
    (h0 : readsPos [a, a'] ℓ.2.2 0 = n) (h1 : readsPos [a, a'] ℓ.2.2 1 = n) :
    CrossFac (R.selAtO laws [a, a'] (optPos [some n, some n]))
      (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ) := by
  classical
  set Sp := R.selAtO laws [a, a'] (optPos [some n, some n]) with hSp
  have hUc := unitOf_readCupT laws cupT ℓ hc
  set rp := readsPos [a, a'] ℓ.2.2 with hrp
  rw [hUc, R.selAt_eq_selAtO laws]
  have hSpe : Sp = R.selAtO laws [a, a'] (fun k => some (rp k)) := by
    rw [hSp]
    refine R.selAtO_congr laws _ _ _ fun k hk => ?_
    rcases k with _ | _ | k
    · simp [optPos, h0]
    · simp [optPos, h1]
    · simp at hk
  obtain ⟨Z, hZ⟩ := hFc n ℓ.2.1 hc.1
  refine ⟨Z, ?_⟩
  rw [← hSpe, Matrix.mul_assoc, ← Matrix.mul_assoc Sp Sp, R.selAtO_absorb laws _ _ _ (fun k _ => Or.inr rfl)]
  exact hZ

end Reads

section CrossPinv

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **The read cup beside the identities of the colour and the letter factors** (the first layer of the bent
crossing), for the readers of its output at the slots of the read cup, these slots agreeing. -/
theorem crossPinv_fac1 {a a' c : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      (Expr.tensor (Expr.id [c]) (Expr.id [a]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
      (Expr.tensor (Expr.id [c]) (Expr.id [a]))) ℓ) (i r : ℕ)
    (h0 : readsPos [a, a'] ℓ.2.1.2.2 0 = i) (h1 : readsPos [a, a'] ℓ.2.1.2.2 1 = i) :
    CrossFac (R.selAtO laws ([a, a'] ++ ([c] ++ [a])) (R.appendPosO [a, a'] (optPos [some i, some i])
        (R.appendPosO [c] (optPos [none]) (optPos [some r]))))
      (R.unitOf laws (Expr.tensor (Expr.comp cupT (readsOn (S := R.signature) [a, a']))
        (Expr.tensor (Expr.id [c]) (Expr.id [a]))) ℓ) := by
  classical
  have hcg := hc.2.1
  have hg1 : R.unitOf laws (Expr.tensor (Expr.id [c]) (Expr.id [a])) ℓ.2.2 = 1 := by
    rw [R.unitOf_tensor_id_left laws [c] (Expr.id [a]) ℓ.2.2 hcg, R.unitOf_id laws [a] _ hcg.2.1, passOnR_one,
      Matrix.submatrix_one_equiv]
  rw [R.unitOf_tensor_one_right laws _ _ ℓ hc hg1, R.selAtO_append laws]
  set Sp := R.selAtO laws [a, a'] (optPos [some i, some i]) with hSp
  set Sq := R.selAtO laws ([c] ++ [a]) (R.appendPosO [c] (optPos [none]) (optPos [some r])) with hSq
  have hcomm : firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq =
      passOn (wordPassage (R.refPassage laws) [a, a']) Sq * firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) :=
    R.firstOn_passOn_comm (wordPassage (R.refPassage laws) [a, a']) (R.selAtO_rightLin laws _ _)
      (fun x => R.selAtO_leftLinear laws _ _ x)
  obtain ⟨Z, hZ⟩ := crossFac_readCupT laws cupT hFc ℓ.2.1 hc.1 i h0 h1
  have core : (firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq) *
      (firstOnR (R.unitOf laws (Expr.comp cupT (readsOn (S := R.signature) [a, a'])) ℓ.2.1)
        (WordIdx R.letterDim ([c] ++ [a])) * firstOnR Z (WordIdx R.letterDim ([c] ++ [a]))) =
      firstOn Sp (WordIdx R.letterDim ([c] ++ [a])) * passOn (wordPassage (R.refPassage laws) [a, a']) Sq := by
    rw [hcomm, firstOnR_mul, Matrix.mul_assoc, ← firstOnR_eq_firstOn, firstOnR_mul, hZ]
  refine ⟨(firstOnR Z (WordIdx R.letterDim ([c] ++ [a]))).submatrix (catEquiv [] ([c] ++ [a]))
    (catEquiv [a, a'] ([c] ++ [a])), ?_⟩
  rw [Matrix.submatrix_mul_equiv (firstOnR _ _) (firstOnR Z _), Matrix.submatrix_mul_equiv, core]

/-- **The bare crossing beside the identities of the letter factors** (the middle layer of the bent crossing): it has a
right inverse. -/
theorem crossPinv_fac2B {a a' c c₁ : Fin R.letters} (E : Expr R.signature [a', c] [c₁, a'])
    (ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ)
    (hWX : RightInvProp R laws _ _ E)
    (Eo : Matrix (R.Reg × WordIdx R.letterDim ([a] ++ ([c₁, a'] ++ [a])))
      (R.Reg × WordIdx R.letterDim ([a] ++ ([c₁, a'] ++ [a]))) L.K) :
    CrossFac Eo (R.unitOf laws (Expr.tensor (Expr.id [a]) (Expr.tensor E (Expr.id [a]))) ℓ) := by
  classical
  obtain ⟨W, hW⟩ := hWX _ hc.2.1.1
  refine crossFac_of_rightInv ⟨R.extLR laws [a] [a] W, ?_⟩
  rw [R.unitOf_tensor_id_id laws [a] [a] E ℓ hc, R.extLR_mul laws, hW, R.extLR_one laws]

/-- **The read cap beside the identities of the letter and the colour factors** (the last layer of the bent
crossing), its two slots agreeing: it has a right inverse. -/
theorem crossPinv_fac3O {a a' c₁ : Fin R.letters} (capT : Expr R.signature [a', a] [])
    (hZ : CapRightInv laws capT)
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
  exact crossFac_of_rightInv ⟨W, hW⟩

/-- **The bent crossing of a bare crossing factors at matched slots** (Lemma 14.51): when the two readers of the read
cup read the number `i` of the output letter and the two readers of the read cap read `i`, the readers of its output
letter at `i` and of its output colour at `kc` factor through it; with `crossPinvX_layerOKB` it sees only the reader of
its input letter at `i`. -/
theorem crossPinvX_facB {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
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
  have L3 := crossPinv_layer3O laws capT hK hZ hF ℓ.2.2.2.2 hcC i kc
  have L2 := crossPinv_layer2B laws E ℓ.2.2.2.1 hcB hFE hsqX hWX i kc (rp 0) (rp 1)
  have F3 := crossPinv_fac3O laws capT hZ ℓ.2.2.2.2 hcC (hk0.trans hk1.symm)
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

end CrossPinv

section Gate

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A cast of the source keeps a factoring layer.** -/
theorem castSource_exists_fac {u u' v : List (Fin R.letters)} (h : u = u') (e : OExpr R.signature u v)
    (Eo : Matrix (R.Reg × WordIdx R.letterDim v) (R.Reg × WordIdx R.letterDim v) L.K)
    (Pp : (ℕ → Option ℕ) → Prop) (ℓ : Expr.Labels R.Perms R.readerCount (castSource h e))
    (hc : R.ConsistentNode laws (castSource h e) ℓ)
    (H : ∀ ℓe, HEq ℓe ℓ → R.ConsistentNode laws e ℓe → ∃ p, Pp p ∧
      Eo * R.unitOf laws e ℓe * R.selAtO laws u p = Eo * R.unitOf laws e ℓe ∧ CrossFac Eo (R.unitOf laws e ℓe)) :
    ∃ p, Pp p ∧ Eo * R.unitOf laws (castSource h e) ℓ * R.selAtO laws u' p = Eo * R.unitOf laws (castSource h e) ℓ ∧
      CrossFac Eo (R.unitOf laws (castSource h e) ℓ) := by
  subst h
  exact H ℓ HEq.rfl hc

/-- **The gate of a crossing wrap by one letter factors at matched slots** (Lemma 14.51): let the identity `eP` of the
port have the value `1`, let the readers of the output of the read cup `rc` of the letter at the number `j` of the dual
letter factor through it, and let the crossings `χ` see only the readers of their input, the letter being read at their
input at `j`, and factor, for the readers of their output reading the letter at `i` and the port word at `o'`. Then the
readers of the output of the gate (the letter at `i`, the port word at `o'`, the dual letter at `j`) factor through its
value. -/
theorem gateXE_fac {w up : List (Fin R.letters)} {a a' : Fin R.letters} (eP : OExpr R.signature w w)
    (rc : OExpr R.signature [] [a, a']) (chiE : OExpr R.signature (w ++ [a]) ([a] ++ up))
    (heP : ∀ ℓP, R.ConsistentNode laws eP ℓP → R.unitOf laws eP ℓP = 1) (i j : ℕ) (o' : ℕ → Option ℕ)
    (ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.gateXE eP rc chiE))
    (hrc : CrossFac (R.selAtO laws [a, a'] (optPos [some j, some j])) (R.unitOf laws rc ℓ.2.1.2.2))
    (hχ : ∀ ℓe : Expr.Labels R.Perms R.readerCount (Expr.tensor chiE (Expr.id [a'])), HEq ℓe ℓ.2.2 →
      R.ConsistentNode laws chiE ℓe.2.1 → ∃ oP : ℕ → Option ℕ,
      R.selAtO laws ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o') * R.unitOf laws chiE ℓe.2.1 *
          R.selAtO laws (w ++ [a]) (R.appendPosO w oP (optPos [some j])) =
        R.selAtO laws ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o') * R.unitOf laws chiE ℓe.2.1 ∧
      CrossFac (R.selAtO laws ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o')) (R.unitOf laws chiE ℓe.2.1))
    (hc : R.ConsistentNode laws (Section14Record.gateXE eP rc chiE) ℓ) :
    CrossFac (R.selAtO laws (([a] ++ up) ++ [a']) (R.appendPosO ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o')
        (optPos [some j])))
      (R.unitOf laws (Section14Record.gateXE eP rc chiE) ℓ) := by
  classical
  have e := R.unitOf_comp laws (Expr.tensor eP rc)
    (castSource (List.append_assoc w [a] [a']) (Expr.tensor chiE (Expr.id [a']))) ℓ hc
  erw [e]
  obtain ⟨p, ⟨oP, rfl⟩, hsq, hL⟩ := castSource_exists_fac laws (List.append_assoc w [a] [a'])
    (Expr.tensor chiE (Expr.id [a']))
    (R.selAtO laws (([a] ++ up) ++ [a']) (R.appendPosO ([a] ++ up) (R.appendPosO [a] (optPos [some i]) o')
      (optPos [some j])))
    (fun p => ∃ oP : ℕ → Option ℕ, p = R.appendPosO (w ++ [a]) (R.appendPosO w oP (optPos [some j]))
      (optPos [some j])) ℓ.2.2 hc.2.1 (fun ℓe he hce => by
        obtain ⟨oP, hsqχ, hfχ⟩ := hχ ℓe he hce.1
        exact ⟨_, ⟨oP, rfl⟩,
          (layerOK_tensor_id_right_reads laws chiE [a'] ℓe hce _ _ _ ⟨hsqχ, hfχ.dich⟩).1,
          crossFac_tensor_id_right_reads laws chiE [a'] ℓe hce _ _ hfχ⟩)
  refine crossFac_comp hsq hL ?_
  have hpos : R.selAtO laws (w ++ ([a] ++ [a'])) (R.appendPosO (w ++ [a]) (R.appendPosO w oP (optPos [some j]))
      (optPos [some j])) = R.selAtO laws (w ++ [a, a']) (R.appendPosO w oP (optPos [some j, some j])) := by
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
  exact crossFac_passOnR_reads laws w oP (optPos [some j, some j]) _ hrc

end Gate

end SymPlGH.Paper.StepsDiscs
