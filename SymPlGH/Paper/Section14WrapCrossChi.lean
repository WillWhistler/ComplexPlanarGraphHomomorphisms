module

public import SymPlGH.Paper.Section14WrapCrossFactor

/-!
# The crossings of a crossing wrap carry the reader of the letter and factor (Lemma 14.51)

In the proof of Lemma 14.51 the crossings of the wrapping letter with the colour wires of the port are unitary and
respect the numbered parts number by number. For a composite `χ` of crossings of one letter with colour wires, the
readers of its output reading the letter at a number (and nothing on the colour wires) see only the reader of the
letter at its input at the same number, and factor through the value of `χ` at a label (`CrossXFac`). This passes maps of value `1`
beside and composites, and it holds for a map squaring the readers with a right inverse; so it holds for the
crossings of a string crossing the branch (`chiGX`) and for those of the colour wires of a side (`sideChiGX`), from
the bent crossings of the letter and the dual colour passing it.

* `CrossXFac`: a map squares the readers at `p` of its input into those at `q` of its output and factors them;
* `crossXFac_congr`, `crossXFac_comp`, `crossXFac_of_square`, `crossXFac_tensor_one_left`,
  `crossXFac_tensor_one_right`: its passage;
* `crossXFac_sideChiGX`, `crossXFac_chiGX`: **the crossings of a side and of a string crossing the branch**.
-/

@[expose] public section

noncomputable section
set_option autoImplicit false

namespace SymPlGH.Paper.StepsDiscs

open Matrix SymPlGH.Evaluation.Odd.Record RecordDatum SymPlGH.Record.Direct
open PlanarCounting.Statement (ExactFieldPresentation)
open scoped Kronecker

section Chi

variable {L : ExactFieldPresentation} {R : RecordDatum L} (laws : R.Laws)

/-- **A map squares, at a label, the readers at the positions `p` of its input into those at `q` of its output, and
these factor through it.** -/
def CrossXFac {u v : List (Fin R.letters)} (p q : ℕ → Option ℕ) (e : OExpr R.signature u v)
    (ℓ : Expr.Labels R.Perms R.readerCount e) : Prop :=
  R.selAtO laws v q * R.unitOf laws e ℓ * R.selAtO laws u p = R.selAtO laws v q * R.unitOf laws e ℓ ∧
    CrossFac (R.selAtO laws v q) (R.unitOf laws e ℓ)

variable {laws}

theorem crossXFac_congr {u v : List (Fin R.letters)} {p p' q q' : ℕ → Option ℕ} {e : OExpr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e}
    (hp : ∀ k, k < u.length → p k = p' k) (hq : ∀ k, k < v.length → q k = q' k) (h : CrossXFac laws p q e ℓ) :
    CrossXFac laws p' q' e ℓ := by
  unfold CrossXFac
  rw [← R.selAtO_congr laws u p p' hp, ← R.selAtO_congr laws v q q' hq]
  exact h

/-- **Composites**: the readers of the middle word at `m`. -/
theorem crossXFac_comp {u v w : List (Fin R.letters)} {p m q : ℕ → Option ℕ} {f : OExpr R.signature u v}
    {g : OExpr R.signature v w} {ℓ : Expr.Labels R.Perms R.readerCount (Expr.comp f g)}
    (hc : R.ConsistentNode laws (Expr.comp f g) ℓ) (hf : CrossXFac laws p m f ℓ.2.1)
    (hg : CrossXFac laws m q g ℓ.2.2) : CrossXFac laws p q (Expr.comp f g) ℓ := by
  unfold CrossXFac
  rw [R.unitOf_comp laws f g ℓ hc]
  obtain ⟨sf, ff⟩ := hf
  obtain ⟨sg, fg⟩ := hg
  have hL := layerOK_comp (⟨sg, fg.dich⟩ : LayerOK _ _ _) (⟨sf, ff.dich⟩ : LayerOK _ _ _)
  exact ⟨by simpa only [Matrix.mul_assoc] using hL.1, crossFac_comp sg fg ff⟩

/-- **A map squaring the readers at a label, with a right inverse there.** -/
theorem crossXFac_of_square {u v : List (Fin R.letters)} {p q : ℕ → Option ℕ} {e : OExpr R.signature u v}
    {ℓ : Expr.Labels R.Perms R.readerCount e}
    (hsq : R.unitOf laws e ℓ * R.selAtO laws u p = R.selAtO laws v q * R.unitOf laws e ℓ)
    (hW : ∃ W : Matrix (R.Reg × WordIdx R.letterDim u) (R.Reg × WordIdx R.letterDim v) L.K,
      R.unitOf laws e ℓ * W = 1) : CrossXFac laws p q e ℓ := by
  classical
  refine ⟨?_, crossFac_of_rightInv hW⟩
  rw [Matrix.mul_assoc, hsq, ← Matrix.mul_assoc, selAtO_idem laws]

/-- **A first map of value `1` beside**, read nowhere. -/
theorem crossXFac_tensor_one_left {w u' v' : List (Fin R.letters)} {f : OExpr R.signature w w}
    {p q : ℕ → Option ℕ} {g : OExpr R.signature u' v'} {ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)}
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (hf : R.unitOf laws f ℓ.2.1 = 1)
    (hg : CrossXFac laws p q g ℓ.2.2) :
    CrossXFac laws (R.appendPosO w (fun _ => none) p) (R.appendPosO w (fun _ => none) q) (Expr.tensor f g) ℓ := by
  unfold CrossXFac
  obtain ⟨sg, fg⟩ := hg
  rw [R.unitOf_tensor_one_left laws f g ℓ hc hf]
  refine ⟨?_, crossFac_passOnR_reads laws w (fun _ => none) q _ fg⟩
  rw [R.selAtO_append_none_left laws, R.selAtO_append_none_left laws, Matrix.submatrix_mul_equiv,
    Matrix.submatrix_mul_equiv]
  simp only [← passOnR_eq_passOn, passOnR_mul, sg]

/-- **A second map of value `1` beside**, read nowhere. -/
theorem crossXFac_tensor_one_right {u v w : List (Fin R.letters)} {g : OExpr R.signature w w}
    {p q : ℕ → Option ℕ} {f : OExpr R.signature u v} {ℓ : Expr.Labels R.Perms R.readerCount (Expr.tensor f g)}
    (hc : R.ConsistentNode laws (Expr.tensor f g) ℓ) (hg1 : R.unitOf laws g ℓ.2.2 = 1)
    (hf : CrossXFac laws p q f ℓ.2.1) :
    CrossXFac laws (R.appendPosO u p (fun _ => none)) (R.appendPosO v q (fun _ => none)) (Expr.tensor f g) ℓ := by
  unfold CrossXFac
  obtain ⟨sf, ff⟩ := hf
  rw [R.unitOf_tensor_one_right laws f g ℓ hc hg1]
  refine ⟨?_, ?_⟩
  · rw [R.selAtO_append_none_right laws, R.selAtO_append_none_right laws, Matrix.submatrix_mul_equiv,
      Matrix.submatrix_mul_equiv]
    simp only [← firstOnR_eq_firstOn, firstOnR_mul, sf]
  · rw [R.selAtO_append_none_right laws]
    obtain ⟨Z, hZ⟩ := ff
    refine ⟨(firstOnR Z (WordIdx R.letterDim w)).submatrix (catEquiv u w) (catEquiv v w), ?_⟩
    rw [Matrix.submatrix_mul_equiv (firstOnR _ _) (firstOnR Z _), Matrix.submatrix_mul_equiv]
    congr 1
    rw [firstOnR_mul, ← firstOnR_eq_firstOn, firstOnR_mul, hZ]

/-- The value of the identities of two words beside each other is `1`. -/
theorem unitOf_id_id_eq_one (w w' : List (Fin R.letters))
    (ℓf : Expr.Labels R.Perms R.readerCount (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')))
    (hc : R.ConsistentNode laws (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')) ℓf) :
    R.unitOf laws (Expr.tensor (Expr.id (S := R.signature) w) (Expr.id w')) ℓf = 1 := by
  rw [R.unitOf_tensor_id_left laws w (Expr.id w') ℓf hc, R.unitOf_id laws w' _ hc.2.1, passOnR_one,
    Matrix.submatrix_one_equiv]

/-- **The crossings of the colour wires of a side with a one-letter port** (`sideChiGX`): when, at the labels of the
pieces, the colour passing the letter `XR` and the dual colour passing it `XD` carry the reader of the letter at `j`
(from the last input letter to the first output letter) and factor, so do the crossings of the side. -/
theorem crossXFac_sideChiGX {a c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))} (j : ℕ)
    {ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.sideChiGX XR XD)}
    (hc : R.ConsistentNode laws (Section14Record.sideChiGX XR XD) ℓ)
    (hR : CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XR ℓ.2.1.2.2)
    (hD : CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XD ℓ.2.2.2.1) :
    CrossXFac laws (optPos [none, none, some j]) (optPos [some j, none, none])
      (Section14Record.sideChiGX XR XD) ℓ := by
  unfold Section14Record.sideChiGX at hc ⊢
  have h1 := crossXFac_tensor_one_left (w := [c'₀]) hc.1 (R.unitOf_id laws [c'₀] _ hc.1.1) hR
  have h2 : CrossXFac laws (R.appendPosO [c'₀] (fun _ => none) (optPos [some j, none]))
      (R.appendPosO ([] ++ ([a] ++ [c'₁])) (optPos [some j, none]) (fun _ => none))
      (castSource (rfl : ([c'₀] ++ ([a] ++ [])) ++ [c₁] = [c'₀] ++ ([a] ++ [c₁])) (Expr.tensor XD (Expr.id [c₁])))
      ℓ.2.2 := by
    refine crossXFac_congr (fun k hk => ?_) (fun k _ => rfl)
      (crossXFac_tensor_one_right (p := optPos [none, some j]) hc.2.1 (R.unitOf_id laws [c₁] _ hc.2.1.2.1) hD)
    rcases k with _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  refine crossXFac_congr (fun k _ => ?_) (fun k _ => ?_) (crossXFac_comp hc h1 h2)
  · rcases k with _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  · rcases k with _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]

set_option maxHeartbeats 1000000 in
/-- **The crossings of a string of one letter crossing the branch** (`chiGX`): when, at the labels of the pieces, the
colour passing the letter `XR` (twice) and the dual colour passing it `XD` carry the reader of the letter at `j` and
factor, so do the crossings of the loop, the branch and the dual colour. -/
theorem crossXFac_chiGX {a c₀ c₁ c'₀ c'₁ : Fin R.letters}
    {XR : OExpr R.signature (([] ++ ([c₀] ++ [a])) ++ []) ([a] ++ [c₁])}
    {XD : OExpr R.signature ([c'₀] ++ ([a] ++ [])) ([] ++ ([a] ++ [c'₁]))} (j : ℕ)
    {ℓ : Expr.Labels R.Perms R.readerCount (Section14Record.chiGX XR XD)}
    (hc : R.ConsistentNode laws (Section14Record.chiGX XR XD) ℓ)
    (hR₁ : CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XR ℓ.2.1.2.2)
    (hR₂ : CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XR ℓ.2.2.2.1.2.2.2.1)
    (hD : CrossXFac laws (optPos [none, some j]) (optPos [some j, none]) XD ℓ.2.2.2.2.2.1) :
    CrossXFac laws (optPos [none, none, none, some j]) (optPos [some j, none, none, none])
      (Section14Record.chiGX XR XD) ℓ := by
  unfold Section14Record.chiGX at hc ⊢
  have h1 := crossXFac_tensor_one_left (w := [c'₀] ++ [c₀]) hc.1 (unitOf_id_id_eq_one [c'₀] [c₀] _ hc.1.1) hR₁
  have hcB := hc.2.1
  have h2 := crossXFac_tensor_one_left (w := [c'₀]) hcB.1 (R.unitOf_id laws [c'₀] _ hcB.1.1)
    (crossXFac_tensor_one_right hcB.1.2.1 (R.unitOf_id laws [c₁] _ hcB.1.2.1.2.1) hR₂)
  have h3 := crossXFac_tensor_one_right (p := optPos [none, some j]) hcB.2.1
    (unitOf_id_id_eq_one [c₁] [c₁] _ hcB.2.1.2.1) hD
  have h3' : CrossXFac laws
      (R.appendPosO [c'₀] (fun _ => none) (R.appendPosO ([a] ++ [c₁]) (optPos [some j, none]) (fun _ => none)))
      (R.appendPosO ([] ++ ([a] ++ [c'₁])) (optPos [some j, none]) (fun _ => none))
      (castSource (rfl : ([c'₀] ++ ([a] ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ (([a] ++ [c₁]) ++ [c₁]))
        (Expr.tensor XD (Expr.tensor (Expr.id [c₁]) (Expr.id [c₁])))) ℓ.2.2.2.2 := by
    refine crossXFac_congr (fun k hk => ?_) (fun k _ => rfl) h3
    rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  have h23 := crossXFac_comp hcB h2 h3'
  have h23' : CrossXFac laws (R.appendPosO ([c'₀] ++ [c₀]) (fun _ => none) (optPos [some j, none]))
      (R.appendPosO ([] ++ ([a] ++ [c'₁])) (optPos [some j, none]) (fun _ => none))
      (castSource (rfl : [c'₀] ++ ((([] ++ ([c₀] ++ [a])) ++ []) ++ [c₁]) = ([c'₀] ++ [c₀]) ++ ([a] ++ [c₁]))
        (Expr.comp (Expr.tensor (Expr.id [c'₀]) (Expr.tensor XR (Expr.id [c₁])))
          (castSource (rfl : ([c'₀] ++ ([a] ++ [])) ++ ([c₁] ++ [c₁]) = [c'₀] ++ (([a] ++ [c₁]) ++ [c₁]))
            (Expr.tensor XD (Expr.tensor (Expr.id [c₁]) (Expr.id [c₁])))))) ℓ.2.2 := by
    refine crossXFac_congr (fun k hk => ?_) (fun k _ => rfl) h23
    rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  refine crossXFac_congr (fun k _ => ?_) (fun k _ => ?_) (crossXFac_comp hc h1 h23')
  · rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]
  · rcases k with _ | _ | _ | _ | k <;> simp [RecordDatum.appendPosO, optPos]

/-- **The colour passing a one-letter port from its left, as the bent crossing of a bare crossing**
(`crossRightX (crossPinvX rc E rk)`): at a label whose two readers of the read cup and two readers of the read cap
read `j`, it carries the reader of the letter at `j` from its last input letter to its first output letter, and these
readers factor through it (`crossPinvX_layerOKB`, `crossPinvX_facB`). -/
theorem crossXFac_crossRightPinv {a a' c c₁ : Fin R.letters} (cupT : Expr R.signature [] [a, a'])
    (hKc : ∀ i j : ℕ, i ≠ j → KillProp R laws (optPos [some i, some j]) _ _ cupT)
    (hFc : ∀ n : ℕ, FactorProp R laws (optPos [some n, some n]) _ _ cupT)
    (E : Expr R.signature [a', c] [c₁, a']) (hFE : ForcedR R laws E)
    (hsqX : ∀ n : ℕ, SquareProp R laws (optPos [some n, none]) (optPos [none, some n]) _ _ E)
    (hWX : RightInvProp R laws _ _ E)
    (capT : Expr R.signature [a', a] [])
    (hK : ∀ i j : ℕ, i ≠ j → ∀ ℓk, R.ConsistentNode laws capT ℓk →
      R.unitOf laws capT ℓk * R.selAt laws [a', a] (fun k => if k = 0 then i else j) = 0)
    (hZ : CapRightInv laws capT) (hF : ForcedR R laws (Expr.comp (readsOn (S := R.signature) [a', a]) capT))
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
  have hL := crossPinvX_layerOKB laws cupT hKc hFc E hFE hsqX hWX capT hK hZ hF ℓ.2.1.2.1 hcP j none
  have hFP := crossPinvX_facB laws cupT hKc hFc E hFE hsqX hWX capT hK hZ hF ℓ.2.1.2.1 hcP j none hu0 hu1 hk0 hk1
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

end Chi

end SymPlGH.Paper.StepsDiscs
